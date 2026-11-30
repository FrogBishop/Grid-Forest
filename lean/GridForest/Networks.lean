import Mathlib.Tactic

/-! A graph is represented by its vertices and its individually indexed undirected edges.
The Boolean incidence map sends a vertex coloring to its differences on the edges.
Its surjectivity is the usual binary independence criterion for a forest. -/
namespace GridForest

structure Net where
  V : Type
  E : Type
  src : E → V
  dst : E → V

namespace Net

def Uniform (G : Net) (col : G.V → Bool) : Prop :=
  ∀ e, col (G.src e) = col (G.dst e)

/-- Two vertices cannot be separated by a union of connected components. -/
def Conn (G : Net) (a b : G.V) : Prop := ∀ col, G.Uniform col → col a = col b

theorem conn_refl (G : Net) (u : G.V) : G.Conn u u := fun _ _ => rfl
theorem conn_symm {G : Net} {u v : G.V} (h : G.Conn u v) : G.Conn v u :=
  fun c hc => (h c hc).symm
theorem conn_trans {G : Net} {u v w : G.V} (h : G.Conn u v) (k : G.Conn v w) :
    G.Conn u w := fun c hc => (h c hc).trans (k c hc)
theorem conn_edge (G : Net) (e : G.E) : G.Conn (G.src e) (G.dst e) := fun _ hc => hc e

def Forest (G : Net) : Prop :=
  ∀ tag : G.E → Bool, ∃ col : G.V → Bool, ∀ e, xor (col (G.src e)) (col (G.dst e)) = tag e

def empty : Net := ⟨Empty, Empty, Empty.elim, Empty.elim⟩

theorem empty_forest : empty.Forest := fun _ => ⟨Empty.elim, fun e => nomatch e⟩

/-- Add a new vertex and one edge for each of its old neighbors. -/
def star (G : Net) {I : Type} (nb : I → G.V) : Net where
  V := Option G.V
  E := G.E ⊕ I
  src := Sum.elim (some ∘ G.src) (fun _ => none)
  dst := Sum.elim (some ∘ G.dst) (some ∘ nb)

theorem star_uniform {G : Net} {I : Type} {nb : I → G.V} {col : Option G.V → Bool} :
    (G.star nb).Uniform col ↔ G.Uniform (col ∘ some) ∧ ∀ i, col none = col (some (nb i)) := by
  constructor
  · intro h
    exact ⟨fun e => h (.inl e), fun i => h (.inr i)⟩
  · rintro ⟨old, spokes⟩ (e|i)
    · exact old e
    · exact spokes i

def Touch (G : Net) {I : Type} (nb : I → G.V) (x : G.V) := ∃ i, G.Conn x (nb i)

private theorem equiv_at {G : Net} {a b z : G.V} (h : G.Conn a b) :
    G.Conn a z ↔ G.Conn b z := ⟨conn_trans (conn_symm h), conn_trans h⟩

theorem star_new {G : Net} {I : Type} {nb : I → G.V} {x : G.V} :
    (G.star nb).Conn (some x) none ↔ G.Touch nb x := by
  classical
  constructor
  · intro h
    by_contra hn
    let col : Option G.V → Bool := fun o => o.elim false (fun v => decide (G.Conn v x))
    have hu : (G.star nb).Uniform col := by
      apply star_uniform.mpr
      constructor
      · intro e
        change decide (G.Conn (G.src e) x) = decide (G.Conn (G.dst e) x)
        simp only [decide_eq_decide]
        exact equiv_at (G.conn_edge e)
      · intro i
        change false = decide (G.Conn (nb i) x)
        have hi : ¬G.Conn (nb i) x := fun hi => hn ⟨i, conn_symm hi⟩
        simp [hi]
    have hh := h col hu
    change decide (G.Conn x x) = false at hh
    simp [G.conn_refl] at hh
  · rintro ⟨i,hi⟩ col hc
    obtain ⟨ho,hs⟩ := star_uniform.mp hc
    exact (hi (col ∘ some) ho).trans (hs i).symm

theorem star_old {G : Net} {I : Type} {nb : I → G.V} {x y : G.V} :
    (G.star nb).Conn (some x) (some y) ↔ G.Conn x y ∨ G.Touch nb x ∧ G.Touch nb y := by
  classical
  constructor
  · intro h
    by_cases xy : G.Conn x y
    · exact Or.inl xy
    right
    have key : ∀ {a b : G.V}, (G.star nb).Conn (some a) (some b) → ¬ G.Conn a b → G.Touch nb a := by
      intro a b hab hne
      by_contra hn
      let col : Option G.V → Bool := fun o => o.elim false (fun v => decide (G.Conn v a))
      have hu : (G.star nb).Uniform col := by
        apply star_uniform.mpr
        constructor
        · intro e
          change decide (G.Conn (G.src e) a) = decide (G.Conn (G.dst e) a)
          exact decide_eq_decide.mpr (equiv_at (G.conn_edge e))
        · intro i
          have hi : ¬G.Conn (nb i) a := fun hi => hn ⟨i, conn_symm hi⟩
          simp [col,hi]
      have hh := hab col hu
      have hb : ¬G.Conn b a := fun hh => hne (conn_symm hh)
      simp [col,G.conn_refl,hb] at hh
    exact ⟨key h xy, key (conn_symm h) (fun h => xy (conn_symm h))⟩
  · rintro (h|⟨hx,hy⟩)
    · exact fun col hc => h (col ∘ some) (star_uniform.mp hc).1
    · exact conn_trans (star_new.mpr hx) (conn_symm (star_new.mpr hy))

private theorem xor_cancel (a b c : Bool) : xor (xor a c) (xor b c) = xor a b := by
  cases a <;> cases b <;> cases c <;> rfl
private theorem xor_false_iff (a b : Bool) : xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

theorem forest_star {G : Net} {I : Type} {nb : I → G.V} :
    (G.star nb).Forest ↔ G.Forest ∧ ∀ i j, G.Conn (nb i) (nb j) → i = j := by
  classical
  constructor
  · intro H
    constructor
    · intro tag
      obtain ⟨col,hc⟩ := H (Sum.elim tag (fun _ => false))
      exact ⟨col ∘ some, fun e => hc (.inl e)⟩
    · intro i j hij
      by_contra ne
      obtain ⟨col,hc⟩ := H (Sum.elim (fun _ => false) (fun k => decide (k=j)))
      have un : G.Uniform (col ∘ some) := fun e => (xor_false_iff _ _).mp (hc (.inl e))
      have eq := hij _ un
      change col (some (nb i)) = col (some (nb j)) at eq
      have hi := hc (Sum.inr i)
      have hj := hc (Sum.inr j)
      change xor (col none) (col (some (nb i))) = decide (i=j) at hi
      change xor (col none) (col (some (nb j))) = decide (j=j) at hj
      rw [eq] at hi
      simp [ne] at hi
      simp at hj
      simp_all
  · rintro ⟨old,sep⟩ tag
    obtain ⟨base,hbase⟩ := old (tag ∘ Sum.inl)
    let needs (v : G.V) := ∃ i, G.Conn v (nb i) ∧ base (nb i) ≠ tag (.inr i)
    let flip (v : G.V) := decide (needs v)
    have un : G.Uniform flip := by
      intro e
      have eq : needs (G.src e) ↔ needs (G.dst e) := by
        simp only [needs, equiv_at (G.conn_edge e)]
      exact decide_eq_decide.mpr eq
    have atNb (i : I) : needs (nb i) ↔ base (nb i) ≠ tag (.inr i) := by
      constructor
      · rintro ⟨j,hj,hbit⟩
        rwa [← sep i j hj] at hbit
      · exact fun h => ⟨i,G.conn_refl _,h⟩
    let color : Option G.V → Bool := fun v => v.elim false (fun x => xor (base x) (flip x))
    refine ⟨color, fun e => ?_⟩
    cases e with
    | inl e =>
      change xor (xor (base _) (flip (G.src e))) (xor (base _) (flip (G.dst e))) = _
      rw [un e, xor_cancel]
      exact hbase e
    | inr i =>
      change xor false (xor (base (nb i)) (decide (needs (nb i)))) = tag (.inr i)
      rw [propext (atNb i)]
      cases base (nb i) <;> cases tag (.inr i) <;> simp

end Net
end GridForest
