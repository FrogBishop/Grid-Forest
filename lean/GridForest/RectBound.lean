import GridForest.Faces

namespace GridForest.Net
open Finset

theorem path_constant {n : Nat} (f : Fin (n+1) → Bool)
    (step : ∀ i : Fin n, f i.castSucc = f i.succ) (j : Fin (n+1)) : f 0 = f j :=
  Fin.induction rfl (fun i ih => ih.trans (step i)) j

private theorem xor_rotate (a b c d : Bool) : (xor a b = xor c d) ↔ (xor a c = xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem xor_zero {a b : Bool} : xor a b = false → a=b := by cases a <;> cases b <;> decide

theorem perimeter {a b : Nat} (ha : 0<a) (hb : 0<b) (s : (rect a b).V→Bool)
    (hf : (rect a b).On s) : 0 < border2 a b (holes s) := by
  classical
  by_contra! zero
  have leftRight (y : Fin (b+1)) : s (0,y) = true ∧ s (Fin.last a,y) = true := by
    have le := Finset.single_le_sum (f := fun y : Fin (b+1) => holes s (0,y) + holes s (Fin.last a,y))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
    unfold border2 at zero
    cases h : s (0,y) <;> cases h' : s (Fin.last a,y) <;> simp_all [holes]
  have topBottom (x : Fin (a+1)) : s (x,0) = true ∧ s (x,Fin.last b) = true := by
    have le := Finset.single_le_sum (f := fun x : Fin (a+1) => holes s (x,0) + holes s (x,Fin.last b))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    unfold border2 at zero
    cases h : s (x,0) <;> cases h' : s (x,Fin.last b) <;> simp_all [holes]
  let mark (x : Fin (a+1)) := decide (x.val=0)
  let tag : (rect a b).E → Bool := Sum.elim
    (fun p => if p.2.val = 0 then xor (mark p.1.castSucc) (mark p.1.succ) else false)
    (fun _ => false)
  obtain ⟨c,hc⟩ := hf tag
  have bottom (i : Fin a) : xor (c (i.castSucc,0)) (mark i.castSucc) =
                            xor (c (i.succ,0)) (mark i.succ) := by
    apply (xor_rotate ..).mp
    exact hc (.inl (i,0)) (topBottom _).1 (topBottom _).1
  have top (i : Fin a) : c (i.castSucc,Fin.last b) = c (i.succ,Fin.last b) := by
    apply xor_zero
    simpa [tag,show b≠0 by omega] using hc (.inl (i,Fin.last b)) (topBottom _).2 (topBottom _).2
  have left (j : Fin b) : c (0,j.castSucc) = c (0,j.succ) :=
    xor_zero (hc (.inr (0,j)) (leftRight _).1 (leftRight _).1)
  have right (j : Fin b) : c (Fin.last a,j.castSucc) = c (Fin.last a,j.succ) :=
    xor_zero (hc (.inr (Fin.last a,j)) (leftRight _).2 (leftRight _).2)
  have same := ((path_constant (fun y => c (0,y)) left (Fin.last b)).trans (path_constant (fun x => c (x,Fin.last b)) top (Fin.last a))).trans
    (path_constant (fun y => c (Fin.last a,y)) right (Fin.last b)).symm
  have diff := path_constant (fun x => xor (c (x,0)) (mark x)) bottom (Fin.last a)
  simp [mark, show a ≠ 0 by omega] at diff
  change c (0,0) = !c (Fin.last a,0) at diff
  rw [same] at diff
  cases he : c (Fin.last a,0) <;> simp [he] at diff

theorem rect_lower {a b : Nat} (ha : 0<a) (hb : 0<b) : a*b+1 ≤ 3*(rect a b).tau := by
  obtain ⟨s,H,hs⟩ := max_attained (rect a b)
  have pos := positive_mask _ (0,0) (prod_loopless (path_loopless a) (path_loopless b))
  have ne := mask_nonempty (s:=s) (hs.symm ▸ pos)
  have bound := forest_edge_lt H ne
  have cov := edge_cover _ s
  have bal := rect_charge a b (holes s)
  have side := perimeter ha hb s H
  have nc := count_add s
  have v : Fintype.card (rect a b).V = (a+1)*(b+1) := by
    simp only [rect,path,prod,Fintype.card_prod,Fintype.card_fin]
  have e : Fintype.card (rect a b).E + 1 = Fintype.card (rect a b).V + a*b := by
    simp only [rect,path,prod,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]; ring
  unfold tau
  omega

theorem explicit_bound {a b c : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    15*(box a b c).maximum + 15 ≤ 9*vol a b c + area a b c + 4*((a+1)+(b+1)+(c+1)) := by
  have h := six_faces a b c
  have u := rect_lower ha hb
  have v := rect_lower hb hc
  have w := rect_lower ha hc
  unfold area vol at *
  nlinarith

theorem cube_upper {m : Nat} (hm : 0<m) : (box m m m).maximum ≤
    (3*(m+1)^3+(m+1)^2+4*(m+1)-5)/5 := by
  have h := explicit_bound hm hm hm
  unfold area vol at h
  have aux : 5*(box m m m).maximum + 5 ≤ 3*(m+1)^3+(m+1)^2+4*(m+1) := by nlinarith
  omega

theorem cube16_upper : (box 15 15 15).maximum ≤ 2519 := by
  have h := six_faces 15 15 15
  have q := rect_lower (a:=15) (b:=15) (by decide) (by decide)
  norm_num [vol,area] at h q
  omega

end GridForest.Net
