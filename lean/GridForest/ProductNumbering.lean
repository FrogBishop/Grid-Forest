import GridForest.Numbering
import GridForest.Strips
import GridForest.Enlargement

namespace GridForest
open Net

structure Footprint (B : Net) (w A : Nat) where
  index : B.V ≃ Fin A
  edges : ∀ u v,(∃ e,B.src e=u ∧ B.dst e=v) ↔
    (index u).val < (index v).val ∧ (index u).val ∈ neighborSlots w (index v).val
  simple : Function.Injective (fun e => (B.src e,B.dst e))

private lemma slot_le {w j i : Nat} (h : i ∈ neighborSlots w j) : i≤j := by
  unfold neighborSlots at h
  split at h <;> split at h <;> simp_all <;> omega

private lemma layer_arith {w A : Nat} (ha : 0<A) (u v : Fin A) (x y : Nat) :
    Prior w A (u.val+A*x) (v.val+A*y) ↔
      (x=y ∧ u.val<v.val ∧ u.val ∈ neighborSlots w v.val) ∨ (x+1=y ∧ u=v) := by
  have hu := u.isLt; have hv := v.isLt
  have norm (u : Fin A) (x : Nat) : (u.val+A*x)%A=u.val := by
    simp [Nat.add_mod,Nat.mod_eq_of_lt u.isLt]
  simp only [Prior,norm]
  have own : v.val ∈ neighborSlots w v.val := by simp [neighborSlots]
  constructor
  · rintro ⟨lt,gap,mem⟩
    have hle := slot_le mem
    rcases lt_trichotomy x y with h|rfl|h
    · right
      have hp : A*x+A ≤ A*y := by simpa [Nat.mul_succ] using Nat.mul_le_mul_left A h
      have hy : x+1=y := by
        by_contra! hn
        have lt' : x+1<y := by omega
        have hpp : A*(x+1)+A ≤ A*y := by simpa [Nat.mul_succ] using Nat.mul_le_mul_left A lt'
        rw [Nat.mul_succ] at hpp
        omega
      exact ⟨hy,Fin.ext (by omega)⟩
    · exact Or.inl ⟨rfl,by omega,mem⟩
    · have hp : A*y+A ≤ A*x := by simpa [Nat.mul_succ] using Nat.mul_le_mul_left A h
      omega
  · rintro (⟨rfl,lt,mem⟩|⟨rfl,rfl⟩)
    · exact ⟨by omega,by omega,mem⟩
    · rw [Nat.mul_succ]
      exact ⟨by omega,by omega,own⟩

def slabIndex {B : Net} {w A : Nat} (f : Footprint B w A) (n : Nat) :
    (B.prod (path n)).V ≃ Fin ((n+1)*A) :=
  (Equiv.prodComm _ _).trans (((Equiv.refl (Fin (n+1))).prodCongr f.index).trans finProdFinEquiv)

theorem slabIndex_val {B : Net} {w A : Nat} (f : Footprint B w A) (n : Nat)
    (p : (B.prod (path n)).V) : (slabIndex f n p).val = (f.index p.1).val + A*p.2.val := rfl

def productNumbering {B : Net} {w A : Nat} (f : Footprint B w A) (ha : 0<A) (n : Nat) :
    Numbering (B.prod (path n)) w A ((n+1)*A) where
  addr := slabIndex f n
  sound := by
    rintro (⟨e,z⟩|⟨x,j⟩)
    · apply (layer_arith ha (f.index (B.src e)) (f.index (B.dst e)) z z).mpr
      exact Or.inl ⟨rfl,(f.edges _ _).mp ⟨e,rfl,rfl⟩⟩
    · apply (layer_arith ha (f.index x) (f.index x) j.val (j.val+1)).mpr
      exact Or.inr ⟨rfl,rfl⟩
  complete := by
    rintro ⟨u,x⟩ ⟨v,y⟩ h
    obtain ⟨hxy,hh⟩|⟨hy,hu⟩ := (layer_arith ha (f.index u) (f.index v) x.val y.val).mp h
    · obtain ⟨e,he,he'⟩ := (f.edges u v).mpr hh
      obtain rfl := Fin.ext hxy
      exact ⟨.inl (e,x),Prod.ext he rfl,Prod.ext he' rfl⟩
    · obtain rfl := f.index.injective hu
      let j : Fin n := ⟨x.val,by have := y.isLt; omega⟩
      exact ⟨.inr (u,j),Prod.ext rfl (Fin.ext rfl),Prod.ext rfl (Fin.ext hy)⟩
  simple := by
    rintro (⟨e,z⟩|⟨u,j⟩) (⟨e',z'⟩|⟨u',j'⟩) h
    · have h₁ := congrArg (fun p : (B.prod (path n)).V × (B.prod (path n)).V => p.1.1) h
      have h₂ := congrArg (fun p : (B.prod (path n)).V × (B.prod (path n)).V => p.2.1) h
      have hz := congrArg (fun p : (B.prod (path n)).V × (B.prod (path n)).V => p.1.2) h
      exact congrArg Sum.inl (Prod.ext (f.simple (Prod.ext h₁ h₂)) hz)
    · have q := congrArg (fun p : (B.prod (path n)).V × (B.prod (path n)).V => p.1.2.val) h
      have r := congrArg (fun p : (B.prod (path n)).V × (B.prod (path n)).V => p.2.2.val) h
      change z.val=j'.val at q
      change z.val=j'.val+1 at r
      omega
    · have q := congrArg (fun p : (B.prod (path n)).V × (B.prod (path n)).V => p.1.2.val) h
      have r := congrArg (fun p : (B.prod (path n)).V × (B.prod (path n)).V => p.2.2.val) h
      change j.val=z'.val at q
      change j.val+1=z'.val at r
      omega
    · have q := congrArg (fun p : (B.prod (path n)).V × (B.prod (path n)).V => p.1.1) h
      have r := congrArg (fun p : (B.prod (path n)).V × (B.prod (path n)).V => p.1.2.val) h
      exact congrArg Sum.inr (Prod.ext q (Fin.ext r))

private def rowFoot (n : Nat) : Footprint (path n) (n+1) (n+1) where
  index := Equiv.refl _
  edges := by
    intro u v
    change (∃ e : Fin n,e.castSucc=u ∧ e.succ=v) ↔ u.val<v.val ∧ u.val ∈ neighborSlots (n+1) v.val
    have hv := v.isLt; have hu := u.isLt
    simp only [neighborSlots,Nat.mod_eq_of_lt hv,if_neg (by omega : ¬ n+1 ≤ v.val),List.append_nil]
    by_cases hz : v.val=0
    · simp [hz]; rintro e rfl he; have := congrArg Fin.val he; simp_all
    · simp only [if_neg hz,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · rintro ⟨e,rfl,rfl⟩
        simp
      · rintro ⟨lt,h|h⟩
        · omega
        · exact ⟨⟨u.val,by omega⟩,Fin.ext rfl,Fin.ext (by change u.val+1=v.val; omega)⟩
  simple := fun _ _ h => Fin.ext (congrArg (fun p : (path n).V × (path n).V => p.1.val) h)

abbrev planeIndex (a b : Nat) : (rect a b).V ≃ Fin ((b+1)*(a+1)) :=
  (Equiv.prodComm _ _).trans finProdFinEquiv

attribute [local instance] Fintype.decidableExistsFintype Fintype.decidableForallFintype

set_option maxRecDepth 20000 in
private def footprint33 : Footprint (rect 2 2) 3 9 where
  index := planeIndex 2 2
  edges := by
    decide
  simple := by
    unfold Function.Injective
    decide

set_option maxRecDepth 20000 in
private def footprint34 : Footprint (rect 2 3) 3 12 where
  index := planeIndex 2 3
  edges := by
    decide
  simple := by
    unfold Function.Injective
    decide

theorem planar_bridge (n k : Nat) :
    (rect n k).maximum = forestNumber (n+1) 1 (k+1) := by
  have hs : Numbering (rect n k) (n+1) ((n+1)*1) ((k+1)*((n+1)*1)) := by
    simpa only [Nat.mul_one] using productNumbering (rowFoot n) (by omega) k
  exact numbered_maximum hs (by omega) (by decide)

theorem box33_bridge (k : Nat) : (box 2 2 k).maximum = forestNumber 3 3 (k+1) :=
  numbered_maximum (productNumbering footprint33 (by decide) k) (by decide) (by decide)

theorem box34_bridge (k : Nat) : (box 2 3 k).maximum = forestNumber 3 4 (k+1) :=
  numbered_maximum (productNumbering footprint34 (by decide) k) (by decide) (by decide)

theorem width10_seed {n : Nat} (hn : 2 ≤ n) : (rect 9 n).tau = 3*n+1 := by
  have H := planar_bridge 9 n
  rw [width10 (by omega)] at H
  unfold tau
  simp only [rect,prod,path,Fintype.card_prod,Fintype.card_fin] at ⊢
  change (10*(n+1)) - (rect 9 n).maximum = _
  omega

/-- Corollary 4.2. A path with m edges has m+1 vertices. -/
theorem rectangular_family {n : Nat} (hn : 2 ≤ n) (t : Nat) :
    (rect (9*2^t) (n*2^t)).tau = 3*n*4^t+1 := by
  have pos : 0<n := by omega
  have pn : 0<(2:Nat)^t := pow_pos (by decide) _
  have bn : 0<(4:Nat)^t := pow_pos (by decide) _
  have u := iterated_enlargement 9 n t
  rw [width10_seed hn] at u
  have l := rect_lower (a:=9*2^t) (b:=n*2^t) (by positivity) (by positivity)
  have p : 2^t*2^t = (4:Nat)^t := by rw [←mul_pow]; rfl
  have e : 9*2^t*(n*2^t)=9*n*4^t := by rw [←p]; ring
  have div : 9*n*(4^t-1)/3 = 3*n*(4^t-1) := by
    rw [show 9*n*(4^t-1)=3*(3*n*(4^t-1)) by ring, Nat.mul_div_cancel_left _ (by decide)]
  rw [div] at u
  rw [e] at l
  have eq : 3*n*(4^t-1)+3*n=3*n*4^t := by
    calc
      _ = 3*n*((4^t-1)+1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel (by omega : 1≤4^t)]
  rw [show 9*n*4^t = 3*(3*n*4^t) by ring] at l
  omega

end GridForest
