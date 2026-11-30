import GridForest.Acyclic
import GridForest.Columns

/-! The five residue classes and the two checkerboard phases used in the bulk lower bound. -/
namespace GridForest.Net
open Finset

def residue {a b : Nat} (p : (rect a b).V) : Fin 5 := ⟨(p.1.val + 2*p.2.val)%5,by omega⟩
def parity {a b c : Nat} (v : (box a b c).V) : Bool := decide ((v.1.1.val+v.1.2.val+v.2.val)%2=1)
def bulkMask (a b c : Nat) (r : Fin 5) (phase : Bool) (v : (box a b c).V) :=
  decide (residue v.1=r) || (parity v == phase)

private def Near {a b : Nat} (p q : (rect a b).V) : Prop :=
  (p.1.val+1=q.1.val ∧ p.2.val=q.2.val) ∨ (q.1.val+1=p.1.val ∧ p.2.val=q.2.val) ∨
  (p.2.val+1=q.2.val ∧ p.1.val=q.1.val) ∨ (q.2.val+1=p.2.val ∧ p.1.val=q.1.val)

private lemma near_symm {a b : Nat} {p q : (rect a b).V} (h : Near p q) : Near q p := by
  unfold Near at *; omega
private lemma edge_near {a b} (e : (rect a b).E) : Near ((rect a b).src e) ((rect a b).dst e) := by
  rcases e with ⟨i,y⟩|⟨x,j⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
private lemma different {a b} {p q : (rect a b).V} (h : Near p q) : residue p ≠ residue q := by
  intro he
  have v := congrArg Fin.val he
  change (p.1.val+2*p.2.val)%5=(q.1.val+2*q.2.val)%5 at v
  unfold Near at h
  omega

private lemma only_one {a b} {p q z : (rect a b).V} (h : Near p q) (k : Near p z)
    (eq : residue q = residue z) : q=z := by
  have e := congrArg Fin.val eq
  change (q.1.val+2*q.2.val)%5=(z.1.val+2*z.2.val)%5 at e
  rcases h with h|h|h|h <;> rcases k with k|k|k|k <;>
    apply Prod.ext <;> apply Fin.ext <;> omega

private lemma different_phase {a b c} (e : (box a b c).E) :
    parity ((box a b c).src e) ≠ parity ((box a b c).dst e) := by
  rcases e with ⟨(⟨i,y⟩|⟨x,j⟩),z⟩|⟨p,k⟩ <;>
    dsimp [parity,rect,prod,path] <;> intro h <;> simp only [decide_eq_decide] at h <;> omega

theorem bulk_forest (a b c : Nat) (r : Fin 5) (phase : Bool) :
    (box a b c).On (bulkMask a b c r phase) := by
  classical
  let B := rect a b
  let Anchor (p : B.V) (w : B.V × B.E) :=
    residue w.1=r ∧ B.key w.2=s(p,w.1)
  have unique {p : B.V} {u v : B.V × B.E} (h : Anchor p u) (k : Anchor p v) : u=v := by
    have near {z : B.V × B.E} (h : Anchor p z) : Near p z.1 := by
      have keyEq : s(B.src z.2,B.dst z.2) = s(p,z.1) := h.2
      rcases Sym2.eq_iff.mp keyEq with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [←h₁,←h₂]; exact edge_near z.2
      · rw [←h₂,←h₁]; exact near_symm (edge_near z.2)
    have eq := only_one (near h) (near k) (h.1.trans k.1.symm)
    exact Prod.ext eq ((rectRank a b).key_injective (h.2.trans (by rw [eq,← k.2])))
  let anchor (p : B.V) := if h : ∃ z,Anchor p z then some h.choose else none
  have assigned {p : B.V} {z : B.V × B.E} (hz : Anchor p z) : anchor p=some z := by
    simp only [anchor,dif_pos (show ∃ z,Anchor p z from ⟨z,hz⟩)]
    exact congrArg some (unique (Classical.choose_spec ⟨z,hz⟩) hz)
  intro tag
  let edgeTag (p : B.V) (n : Nat) := if hn:n<c then tag (.inr (p,⟨n,hn⟩)) else false
  let line (p : B.V) (z : Fin (c+1)) := pathColor (edgeTag p) z.val
  let col : (box a b c).V→Bool := fun (p,z) => if residue p=r then line p z else
    (anchor p).elim false (fun t => xor (line t.1 z) (tag (.inl (t.2,z))))
  refine ⟨col,fun e hs hd => ?_⟩
  have diff := different_phase e
  have either : residue ((box a b c).src e).1 = r ∨ residue ((box a b c).dst e).1 = r := by
    have s₁ : residue ((box a b c).src e).1 = r ∨ parity ((box a b c).src e) = phase := by
      simpa only [bulkMask,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] using hs
    have s₂ : residue ((box a b c).dst e).1 = r ∨ parity ((box a b c).dst e) = phase := by
      simpa only [bulkMask,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] using hd
    rcases s₁ with h|h
    · exact Or.inl h
    rcases s₂ with j|j
    · exact Or.inr j
    exact (diff (h.trans j.symm)).elim
  rcases e with ⟨e,z⟩|⟨p,j⟩
  · change residue (B.src e)=r ∨ residue (B.dst e)=r at either
    have ne := different (edge_near e)
    change xor (col (B.src e,z)) (col (B.dst e,z)) = _
    rcases either with h|h
    · have n : residue (B.dst e) ≠ r := fun v => ne (h.trans v.symm)
      have ah := assigned (p:=B.dst e) (z:=(B.src e,e)) ⟨h,Sym2.eq_swap⟩
      simp only [col,if_pos h,if_neg n,ah,Option.elim_some]
      cases line (B.src e) z <;> cases tag (.inl (e,z)) <;> rfl
    · have n : residue (B.src e) ≠ r := fun v => ne (v.trans h.symm)
      have ah := assigned (p:=B.src e) (z:=(B.dst e,e)) ⟨h,rfl⟩
      simp only [col,if_pos h,if_neg n,ah,Option.elim_some]
      cases line (B.dst e) z <;> cases tag (.inl (e,z)) <;> rfl
  · change residue p=r ∨ residue p=r at either
    have h := either.elim id id
    change xor (col (p,j.castSucc)) (col (p,j.succ)) = _
    simp only [col,h,if_true,line,Fin.coe_castSucc,Fin.val_succ,pathColor_step]
    simp [edgeTag,j.isLt]

private theorem sixChoices : ∀ (s : Fin 5) (b : Bool),
    (∑ r : Fin 5, ∑ p : Bool, (decide (s=r) || (b==p)).toNat) = 6 := by decide

/-- The constructive three-fifths lower bound used in Sections 1, 2 and 5. -/
theorem bulk_lower (a b c : Nat) : 3*vol a b c ≤ 5*(box a b c).maximum := by
  let G := box a b c
  have bound (r : Fin 5) (p : Bool) := le_maximum (bulk_forest a b c r p)
  have h : ∑ r : Fin 5, ∑ p : Bool, count (bulkMask a b c r p) ≤
      ∑ _ : Fin 5, ∑ _ : Bool, G.maximum :=
    Finset.sum_le_sum (fun r _ => Finset.sum_le_sum (fun p _ => bound r p))
  have total : ∑ r : Fin 5, ∑ p : Bool, count (bulkMask a b c r p) = 6*vol a b c := by
    unfold count
    calc
      _ = ∑ v : G.V, ∑ r : Fin 5, ∑ p : Bool, (bulkMask a b c r p v).toNat := by
        rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun v r => ∑ p:Bool,(bulkMask a b c r p v).toNat)]
        apply Finset.sum_congr rfl
        intro r _
        exact Finset.sum_comm
      _ = ∑ _ : G.V, 6 := Finset.sum_congr rfl (fun v _ => sixChoices (residue v.1) (parity v))
      _ = _ := by simp [G,box,rect,prod,path,vol,Nat.mul_comm]
  rw [total] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,Fintype.card_fin, nsmul_eq_mul] at h
  change 3*vol a b c ≤ 5*G.maximum
  omega

end GridForest.Net
