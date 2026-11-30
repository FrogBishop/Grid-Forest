import GridForest.ProductNumbering
import GridForest.Bulk

/-! Public statements for FrogBishop's *Maximum induced forests in finite grid boxes*.
All parameters of F₂ and F₃ below count vertices, exactly as in the paper. -/
namespace GridForest.Paper
open GridForest.Net

noncomputable def F₂ : Nat → Nat → Nat
  | m+1,n+1 => (rect m n).maximum
  | _,_ => 0

noncomputable def F₃ : Nat → Nat → Nat → Nat
  | a+1,b+1,c+1 => (box a b c).maximum
  | _,_,_ => 0

noncomputable def τ₂ (m n : Nat) := m*n-F₂ m n

private theorem tau_succ (a b : Nat) : τ₂ (a+1) (b+1)=(rect a b).tau := by
  simp only [τ₂,F₂,tau,rect,prod,path,Fintype.card_prod,Fintype.card_fin]

/-- Theorem 2.1. -/
theorem sixFaceUpper (a b c : Nat) (ha : 2≤a) (hb : 2≤b) (hc : 2≤c) :
    F₃ a b c ≤ (3*(a*b*c)+(a*b+b*c+a*c)-1-2*(τ₂ a b+τ₂ b c+τ₂ a c))/5 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
  simp only [F₃,tau_succ,Nat.succ_eq_add_one]
  have h := six_faces x y z
  unfold vol area at h
  omega

/-- Equation (2), with natural division expressing the ceiling. -/
theorem planarLower (m n : Nat) (hm : 2≤m) (hn : 2≤n) : ((m-1)*(n-1)+3)/3 ≤ τ₂ m n := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  rw [tau_succ]
  simp only [Nat.add_one_sub_one,Nat.succ_sub_one]
  have H := rect_lower (a:=a) (b:=b) (by omega) (by omega)
  omega

/-- Corollary 2.2. -/
theorem explicitUpper (a b c : Nat) (ha : 2≤a) (hb : 2≤b) (hc : 2≤c) :
    F₃ a b c ≤ (9*(a*b*c)+(a*b+b*c+a*c)+4*(a+b+c)-15)/15 := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
  obtain ⟨y,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c≠0)
  have h := explicit_bound (a:=x) (b:=y) (c:=z) (by omega) (by omega) (by omega)
  unfold vol area at h
  simp only [F₃,Nat.succ_eq_add_one]; omega

theorem threeFifths (a b c : Nat) : 3*(a*b*c) ≤ 5*F₃ a b c := by
  cases a <;> cases b <;> cases c <;> try {simp [F₃]; done}
  exact bulk_lower ..

theorem example16 : 2458 ≤ F₃ 16 16 16 ∧ F₃ 16 16 16 ≤ 2519 := by
  have h := threeFifths 16 16 16
  exact ⟨by omega,cube16_upper⟩

/-- Theorem 3.1. -/
theorem box34 (k : Nat) (hk : 0<k) : F₃ 3 4 k = (23*k+4)/3 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  exact (box34_bridge n).trans (strip34 _ (by omega))

theorem box33 (k : Nat) (hk : 0<k) : F₃ 3 3 k=curve33 k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  exact (box33_bridge n).trans (strip33_all _ (by omega))

theorem box33Period (k : Nat) (hk : 0<k) : F₃ 3 3 (k+10) = F₃ 3 3 k+58 := by
  rw [box33 _ (by omega), box33 _ hk, curve33_step k hk]

theorem box33Initial : (List.range 10).map (fun i => F₃ 3 3 (i+1)) =
    [7,12,18,24,30,35,41,47,53,59] := by
  calc
    _ = (List.range 10).map (fun i => curve33 (i+1)) :=
      List.map_eq_map_iff.mpr (fun i _ => box33 _ (by omega))
    _ = _ := by decide

/-- Theorem 3.2. -/
theorem rect8 (k : Nat) (hk : 0<k) : F₂ 8 k = (17*k+4)/3 + (if k=1 ∨ k=5 then 1 else 0) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  exact (planar_bridge 7 n).trans (width8 _ (by omega))

theorem rect10 (k : Nat) (hk : 3≤k) : F₂ 10 k = 7*k+2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  exact (planar_bridge 9 n).trans (width10 hk)

theorem rect10Short : F₂ 10 1 = 10 ∧ F₂ 10 2 = 15 := by
  exact ⟨(planar_bridge 9 0).trans (width10_all 1 (by decide)),
        (planar_bridge 9 1).trans (width10_all 2 (by decide))⟩

/-- Proposition 4.1. -/
theorem fourColumns (t : Nat) (ht : 0<t) : F₃ 4 4 (2*t)=20*t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  rw [show 2*(n+1) = (2*n+1)+1 by omega]
  exact four_columns n

/-- Corollary 4.2, with both deletion and retention counts. -/
theorem rectangularFamily (k t : Nat) (hk : 3≤k) :
    let m := 9*2^t+1
    let n := (k-1)*2^t+1
    τ₂ m n = 3*(k-1)*4^t+1 ∧ F₂ m n = m*n-3*(k-1)*4^t-1 := by
  dsimp only
  have h := rectangular_family (n:=k-1) (by omega) t
  have z := tau_succ (9*2^t) ((k-1)*2^t)
  constructor
  · exact z.trans h
  · have pos : 0<3*(k-1)*4^t+1 := Nat.zero_lt_succ _
    unfold τ₂ at z
    omega

end GridForest.Paper
