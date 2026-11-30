import GridForest.RectBound

namespace GridForest.Net
open Finset

def classes (G : Net) : Setoid G.V where
  r := G.Conn
  iseqv := ⟨G.conn_refl,conn_symm,conn_trans⟩

abbrev Components (G : Net) := Quotient G.classes
def classOf (G : Net) (v : G.V) : G.Components := Quotient.mk _ v

private lemma xor_mix (a b c d : Bool) : xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
private lemma xor_equal (a b : Bool) : (a ^^ b)=false ↔ a=b := by cases a <;> cases b <;> decide

/-- Counting edge differences and one free color per component gives Euler's forest identity. -/
theorem euler (G : Net) [Fintype G.V] [Fintype G.E] (H : G.Forest) :
    Fintype.card G.V = Fintype.card G.E + Nat.card G.Components := by
  classical
  letI := Fintype.ofFinite G.Components
  let read (c : G.V→Bool) : (G.E→Bool) × (G.Components→Bool) :=
    (fun e => c (G.src e) ^^ c (G.dst e), fun q => c q.out)
  have class_edge (e : G.E) : G.classOf (G.src e) = G.classOf (G.dst e) := Quotient.sound (G.conn_edge e)
  have class_rep (x : G.V) : G.Conn x (G.classOf x).out := by
    apply @Quotient.exact _ G.classes x (G.classOf x).out
    exact (Quotient.out_eq _).symm
  have inject : Function.Injective read := by
    intro f g eq
    have uniform : G.Uniform (fun x => f x ^^ g x) := by
      intro e
      have h := congrFun (congrArg Prod.fst eq) e
      change (f (G.src e) ^^ f (G.dst e)) = (g (G.src e) ^^ g (G.dst e)) at h
      apply (xor_equal ..).mp
      change xor (xor (f (G.src e)) (g (G.src e))) (xor (f (G.dst e)) (g (G.dst e))) = false
      rw [xor_mix,h,Bool.xor_self]
    funext x
    have h := class_rep x _ uniform
    have q := congrFun (congrArg Prod.snd eq) (G.classOf x)
    change f (G.classOf x).out = g (G.classOf x).out at q
    change (f x ^^ g x) = (f (G.classOf x).out ^^ g (G.classOf x).out) at h
    rw [q,Bool.xor_self] at h
    exact (xor_equal ..).mp h
  have surj : Function.Surjective read := by
    rintro ⟨tag,root⟩
    obtain ⟨c,hc⟩ := H tag
    let adjust (q : G.Components) := c q.out ^^ root q
    refine ⟨fun x => c x ^^ adjust (G.classOf x),Prod.ext ?_ ?_⟩
    · funext e
      change xor (xor (c (G.src e)) (adjust (G.classOf (G.src e)))) (xor (c (G.dst e)) (adjust (G.classOf (G.dst e)))) = tag e
      rw [xor_mix,class_edge,Bool.xor_self,Bool.xor_false,hc]
    · funext q
      change (c q.out ^^ (c (G.classOf q.out).out ^^ root (G.classOf q.out))) = root q
      have eq : G.classOf q.out = q := Quotient.out_eq _
      rw [eq]
      cases c q.out <;> cases root q <;> rfl
  have countEq := Fintype.card_congr (Equiv.ofBijective read ⟨inject,surj⟩)
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,←Nat.pow_add] at countEq
  have mono : StrictMono (fun n : Nat => 2^n) := fun _ _ h => Nat.pow_lt_pow_right (by decide) h
  simpa only [Nat.card_eq_fintype_card] using mono.injective countEq

def restricted (G : Net) (s : G.V→Bool) : Net where
  V := {x // s x=true}
  E := {e // G.edgeMask s e=true}
  src e := ⟨G.src e.1,(Bool.and_eq_true_iff.mp e.2).1⟩
  dst e := ⟨G.dst e.1,(Bool.and_eq_true_iff.mp e.2).2⟩

theorem restrict_forest {G : Net} {s : G.V→Bool} (h : G.On s) : (G.restricted s).Forest := by
  classical
  intro tag
  let extend (e : G.E) := if h : G.edgeMask s e then tag ⟨e,h⟩ else false
  obtain ⟨c,hc⟩ := h extend
  refine ⟨fun x => c x.1,fun e => ?_⟩
  simpa [extend,e.2] using hc e.1 ((G.restricted s).src e).2 ((G.restricted s).dst e).2

theorem active_euler {G : Net} [Fintype G.V] [Fintype G.E] {s : G.V→Bool} (h : G.On s) :
    count s = count (G.edgeMask s) + Nat.card (G.restricted s).Components := by
  classical
  letI : Fintype (G.restricted s).V := inferInstanceAs (Fintype {x : G.V // s x=true})
  letI : Fintype (G.restricted s).E := inferInstanceAs (Fintype {e : G.E // G.edgeMask s e=true})
  have eq := (G.restricted s).euler (restrict_forest h)
  change Fintype.card {x : G.V // s x=true} = Fintype.card {e : G.E // G.edgeMask s e=true} + _ at eq
  simpa only [card_kept] using eq

theorem edge_cover_exact (G : Net) [Fintype G.E] (s : G.V→Bool) :
    count (G.edgeMask s) + G.charge (holes s) =
    Fintype.card G.E + count (G.edgeMask (fun v => !s v)) := by
  unfold count charge
  rw [←Finset.sum_add_distrib]
  have h : Fintype.card G.E = ∑ _ : G.E,1 := by simp
  rw [h,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  cases h₁ : s (G.src e) <;> cases h₂ : s (G.dst e) <;> simp [holes,edgeMask,h₁,h₂]

/-- Equation (1) in an additive form valid even for degenerate positive side lengths. -/
theorem six_face_identity (a b c : Nat) (s : (box a b c).V→Bool) (hs : (box a b c).On s) :
    let G := box a b c
    5*(∑ v,holes s v) + area a b c =
      2*vol a b c + Nat.card (G.restricted s).Components +
      count (G.edgeMask (fun v => !s v)) + border3 a b c (holes s) := by
  dsimp only
  have H := active_euler hs
  have cov := edge_cover_exact (box a b c) s
  have bal := box_charge a b c (holes s)
  have cnt := count_add s
  have vs : Fintype.card (box a b c).V = vol a b c := by
    simp only [box,rect,prod,path,vol,Fintype.card_prod,Fintype.card_fin]
  have es : Fintype.card (box a b c).E + area a b c = 3*vol a b c := by
    simp only [box,rect,prod,path,vol,area,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin]; ring
  dsimp only [box,rect,prod,path] at *
  omega

end GridForest.Net
