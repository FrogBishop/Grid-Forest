import GridForest.RectBound

namespace GridForest.Net
open Finset

/-- Even fine coordinates are old sites and odd fine coordinates are midpoints. -/
def parityEquiv (n : Nat) : Fin (n+1) ⊕ Fin n ≃ Fin (2*n+1) where
  toFun
    | .inl x => ⟨2*x.val,by have := x.isLt; omega⟩
    | .inr e => ⟨2*e.val+1,by have := e.isLt; omega⟩
  invFun x := if h : x.val%2=0 then Sum.inl ⟨x.val/2,by have := x.isLt; omega⟩
    else Sum.inr ⟨x.val/2,by have := x.isLt; omega⟩
  left_inv := by
    rintro (x|x) <;> simp
    all_goals apply Fin.ext
    all_goals simp
    all_goals omega
  right_inv := by
    intro x
    by_cases h : x.val%2=0 <;> simp only [h,dif_pos,dif_neg] <;> apply Fin.ext <;> dsimp <;> omega

def half (n : Nat) (e : Fin n) (second : Bool) : Fin (2*n) :=
  ⟨2*e.val+second.toNat,by
    have := e.isLt
    cases second <;> simp
    all_goals omega⟩

lemma all_halves {n : Nat} (x : Fin (2*n)) : ∃ (e : Fin n) (b : Bool), x = half n e b := by
  refine ⟨⟨x.val/2,by have := x.isLt; omega⟩,decide (x.val%2=1),?_⟩
  apply Fin.ext
  by_cases h : x.val%2=1 <;> simp [half,h] <;> omega

abbrev ev (n : Nat) (x : Fin (n+1)) := (parityEquiv n) (Sum.inl x)
abbrev od (n : Nat) (x : Fin n) := (parityEquiv n) (Sum.inr x)
private lemma first_src {n} (e : Fin n) : (half n e false).castSucc = ev n e.castSucc := rfl
private lemma first_dst {n} (e : Fin n) : (half n e false).succ = od n e := rfl
private lemma second_src {n} (e : Fin n) : (half n e true).castSucc = od n e := rfl
private lemma second_dst {n} (e : Fin n) : (half n e true).succ = ev n e.succ := by
  apply Fin.ext; change 2*e.val+1+1 = 2*(e.val+1); omega

def refineMask {a b} (s : (rect a b).V→Bool) (p : (rect (2*a) (2*b)).V) :=
  match (parityEquiv a).symm p.1, (parityEquiv b).symm p.2 with
  | .inl x,.inl y => s (x,y)
  | .inr _,.inr _ => false
  | _,_ => true

def halfEdge {a b} (e : (rect a b).E) (second : Bool) : (rect (2*a) (2*b)).E :=
  match e with
  | .inl (i,y) => .inl (half a i second,ev b y)
  | .inr (x,j) => .inr (ev a x,half b j second)

private def midpoint (held u v t₁ t₂ : Bool) := if held then xor u t₁ else xor v t₂

private lemma first_color (u v t₁ t₂ : Bool) :
    xor u (midpoint true u v t₁ t₂) = t₁ := by cases u <;> cases t₁ <;> rfl

private lemma second_color (held u v t₁ t₂ : Bool)
    (h : held = true → xor u v = xor t₁ t₂) :
    xor (midpoint held u v t₁ t₂) v = t₂ := by
  cases held <;> cases u <;> cases v <;> cases t₁ <;> cases t₂ <;> simp_all [midpoint]

theorem refinement_forest {a b : Nat} {s : (rect a b).V→Bool} (H : (rect a b).On s) :
    (rect (2*a) (2*b)).On (refineMask s) := by
  intro tag
  let coarse (e : (rect a b).E) := xor (tag (halfEdge e false)) (tag (halfEdge e true))
  obtain ⟨col,hcol⟩ := H coarse
  let mid (e : (rect a b).E) := midpoint (s ((rect a b).src e)) (col ((rect a b).src e))
     (col ((rect a b).dst e)) (tag (halfEdge e false)) (tag (halfEdge e true))
  let paint (p : (rect (2*a) (2*b)).V) :=
    match (parityEquiv a).symm p.1,(parityEquiv b).symm p.2 with
    | .inl x,.inl y => col (x,y)
    | .inr i,.inl y => mid (.inl (i,y))
    | .inl x,.inr j => mid (.inr (x,j))
    | .inr _,.inr _ => false
  have lc (e : (rect a b).E) (h : s ((rect a b).src e) = true) :
      xor (col ((rect a b).src e)) (mid e) = tag (halfEdge e false) := by
    simp only [mid,h]; apply first_color
  have rc (e : (rect a b).E) (h : s ((rect a b).dst e) = true) :
      xor (mid e) (col ((rect a b).dst e)) = tag (halfEdge e true) :=
    second_color _ _ _ _ _ (fun h' => hcol e h' h)
  refine ⟨paint,?_⟩
  rintro (⟨i,y⟩|⟨x,j⟩) h₁ h₂
  · obtain ⟨e,t,rfl⟩ := all_halves i
    obtain ⟨y,rfl⟩ := (parityEquiv b).surjective y
    cases t <;> cases y with
    | inl y =>
      all_goals
        simp only [prod,path, refineMask,paint, first_src,first_dst,second_src,second_dst,
          ev,od,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] at h₁ h₂ ⊢
        first | exact lc (.inl (e,y)) h₁ | exact rc (.inl (e,y)) h₂
    | inr y =>
      all_goals
        simp only [prod,path,refineMask, first_src,first_dst,second_src,second_dst,
          ev,od,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] at h₁ h₂
        contradiction
  · obtain ⟨e,t,rfl⟩ := all_halves j
    obtain ⟨x,rfl⟩ := (parityEquiv a).surjective x
    cases t <;> cases x with
    | inl x =>
      all_goals
        simp only [prod,path,refineMask,paint,first_src,first_dst,second_src,second_dst,
          ev,od,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] at h₁ h₂ ⊢
        first | exact lc (.inr (x,e)) h₁ | exact rc (.inr (x,e)) h₂
    | inr x =>
      all_goals
        simp only [prod,path,refineMask,first_src,first_dst,second_src,second_dst,
          ev,od,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr] at h₁ h₂
        contradiction

theorem refinement_holes {a b} (s : (rect a b).V→Bool) :
    (∑ p, holes (refineMask s) p) = a*b+∑ p, holes s p := by
  let X := parityEquiv a
  let Y := parityEquiv b
  change (∑ p : Fin (2*a+1) × Fin (2*b+1), _) = a*b+∑ p : Fin (a+1) × Fin (b+1), _
  rw [← (X.prodCongr Y).sum_comp (fun p => holes (refineMask s) p)]
  simp [X,Y,Fintype.sum_prod_type,Fintype.sum_sum_type,holes,refineMask,Equiv.prodCongr_apply]
  omega

theorem enlargement (a b : Nat) :
    (rect (2*a) (2*b)).tau ≤ a*b + (rect a b).tau := by
  obtain ⟨s,hs,hm⟩ := max_attained (rect a b)
  have H := tau_le_holes (refinement_forest hs)
  rw [refinement_holes] at H
  have count := count_add s
  unfold tau
  unfold tau at H
  omega

theorem iterated_enlargement (a b t : Nat) :
    (rect (a*2^t) (b*2^t)).tau ≤
    (rect a b).tau + (a*b*(4^t-1))/3 := by
  induction t with
  | zero =>
    change (rect (a*1) (b*1)).tau ≤ (rect a b).tau + a*b*(1-1)/3
    rw [Nat.mul_one,Nat.mul_one]; omega
  | succ t ih =>
    have h := enlargement (a*2^t) (b*2^t)
    rw [show a*2^(t+1)=2*(a*2^t) by ring,show b*2^(t+1)=2*(b*2^t) by ring]
    have pos : 0<4^t := pow_pos (by decide) _
    have powEq : (2:Nat)^t*2^t=4^t := by rw [←mul_pow]; rfl
    have mulEq : a*2^t*(b*2^t)=a*b*4^t := by rw [←powEq]; ring
    have hSub : 4^(t+1)-1 = (4^t-1)+3*4^t := by rw [pow_succ]; omega
    rw [mulEq] at h
    rw [hSub,Nat.mul_add,show a*b*(3*4^t)=3*(a*b*4^t) by ring]
    omega

end GridForest.Net
