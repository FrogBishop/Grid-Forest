import GridForest.RectBound
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! The incidence specification agrees with mathlib's ordinary absence of cycles. -/
namespace GridForest.Net

def key (G : Net) (e : G.E) : Sym2 G.V := s(G.src e,G.dst e)

def keptGraph (G : Net) (hl : G.Loopless) (keep : G.V→Bool) : SimpleGraph G.V where
  Adj x y := ∃ e, keep (G.src e)=true ∧ keep (G.dst e)=true ∧ G.key e=s(x,y)
  symm := by
    rintro x y ⟨e,a,b,h⟩
    exact ⟨e,a,b,h.trans Sym2.eq_swap⟩
  loopless := by
    rintro x ⟨e,_,_,h⟩
    rcases Sym2.eq_iff.mp h with ⟨a,b⟩|⟨a,b⟩ <;> exact hl e (a.trans b.symm)

private theorem walk_constant {V : Type} {H : SimpleGraph V} (col : V→Bool)
    (hc : ∀ {u v}, H.Adj u v → col u=col v) {u v : V} (reach : H.Reachable u v) : col u=col v := by
  obtain ⟨p⟩ := reach
  induction p with
  | nil => rfl
  | cons he _ ih => exact (hc he).trans ih

private lemma xor_zero' (x y : Bool) : xor x y = false ↔ x=y := by cases x <;> cases y <;> decide
private lemma xor_ne' (x y : Bool) : xor x y = true ↔ x≠y := by cases x <;> cases y <;> decide
private lemma xor_sum (a b c d : Bool) :
    xor (xor a b) (xor c d) = xor (xor a c) (xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem on_iff_acyclic (G : Net) [Fintype G.E] (hl : G.Loopless)
    (simple : Function.Injective G.key) (s : G.V→Bool) :
    G.On s ↔ (G.keptGraph hl s).IsAcyclic := by
  classical
  let H := G.keptGraph hl s
  change G.On s ↔ H.IsAcyclic
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  constructor
  · intro hf u v hadj
    apply SimpleGraph.isBridge_iff.mpr
    refine ⟨hadj, ?_⟩
    obtain ⟨e,hs,hd,he⟩ := hadj
    obtain ⟨col,hc⟩ := hf (fun j => decide (j=e))
    have diff : col u ≠ col v := by
      have hh := hc e hs hd
      simp only [decide_true] at hh
      have ne := (xor_ne' _ _).mp hh
      rcases Sym2.eq_iff.mp he with ⟨a,b⟩|⟨a,b⟩
      · simpa [a,b] using ne
      · simpa [a,b] using Ne.symm ne
    intro reach
    apply diff
    apply walk_constant col _ reach
    intro a b adj
    obtain ⟨edge,other⟩ := (SimpleGraph.sdiff_adj ..).mp adj
    obtain ⟨j,ja,jb,je⟩ := edge
    have different : j≠e := by
      rintro rfl
      apply other
      exact (SimpleGraph.fromEdgeSet_adj _).mpr ⟨je.symm.trans he, H.ne_of_adj ⟨j,ja,jb,je⟩⟩
    have hbit := hc j ja jb
    simp only [decide_eq_false different] at hbit
    have eq := (xor_zero' _ _).mp hbit
    rcases Sym2.eq_iff.mp je with ⟨a',b'⟩|⟨a',b'⟩
    · simpa [a',b'] using eq
    · simpa [a',b'] using eq.symm
  · intro bridges
    have isolate (e : G.E) : ∃ col : G.V → Bool, ∀ j,s (G.src j)=true → s (G.dst j)=true →
        xor (col (G.src j)) (col (G.dst j)) = decide (j=e) := by
      by_cases active : s (G.src e)=true ∧ s (G.dst e)=true
      · let D := H \ SimpleGraph.fromEdgeSet {G.key e}
        have notReach : ¬D.Reachable (G.src e) (G.dst e) :=
          (SimpleGraph.isBridge_iff.mp (bridges (show H.Adj (G.src e) (G.dst e) from
            ⟨e, active.1,active.2,rfl⟩))).2
        let col (v : G.V) := decide (D.Reachable (G.src e) v)
        refine ⟨col, fun j hj hk => ?_⟩
        by_cases eq : j=e
        · subst j
          simp [col,SimpleGraph.Reachable.refl,notReach]
        · have adj : D.Adj (G.src j) (G.dst j) := by
            apply (SimpleGraph.sdiff_adj ..).mpr
            refine ⟨⟨j,hj,hk,rfl⟩,?_⟩
            intro same
            exact eq (simple ((SimpleGraph.fromEdgeSet_adj _).mp same).1)
          have same : col (G.src j) = col (G.dst j) := decide_eq_decide.mpr
            ⟨fun h => h.trans adj.reachable, fun h => h.trans adj.symm.reachable⟩
          simp [same,eq]
      · refine ⟨fun _ => false,fun j a b => ?_⟩
        have ne : j≠e := by rintro rfl; exact active ⟨a,b⟩
        simp [ne]
    have sumCuts (S : Finset G.E) : ∃ col : G.V→Bool, ∀ j,s (G.src j)=true → s (G.dst j)=true →
        xor (col (G.src j)) (col (G.dst j)) = decide (j∈S) := by
      induction S using Finset.induction_on with
      | empty => exact ⟨fun _ => false, by simp⟩
      | insert e S he ih =>
        obtain ⟨c,hc⟩ := isolate e
        obtain ⟨d,hd⟩ := ih
        refine ⟨fun v => xor (c v) (d v),fun j a b => ?_⟩
        rw [xor_sum,hc _ a b,hd _ a b]
        by_cases eq : j=e <;> by_cases mem : j∈S <;> simp_all
    intro tag
    obtain ⟨col, hcol⟩ := sumCuts (Finset.univ.filter (fun e => tag e=true))
    exact ⟨col,fun j a b => by simpa using hcol j a b⟩

/-- An orientation increasing an integer height by one, with distinct ordered edges. -/
structure Ranked (G : Net) where
  height : G.V→Nat
  step : ∀ e,height (G.dst e)=height (G.src e)+1
  simple : Function.Injective (fun e => (G.src e,G.dst e))

theorem Ranked.loopless {G : Net} (r : Ranked G) : G.Loopless := by
  intro e he
  have h := r.step e
  rw [he] at h
  omega

theorem Ranked.key_injective {G : Net} (r : Ranked G) : Function.Injective G.key := by
  intro i j he
  rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact r.simple (Prod.ext h₁ h₂)
  · have a := r.step i; have b := r.step j
    rw [h₁,h₂] at a
    omega

def pathRank (a : Nat) : Ranked (path a) where
  height := Fin.val
  step _ := rfl
  simple := fun _ _ he => Fin.ext (congrArg (fun p : (path a).V × (path a).V => p.1.val) he)

def Ranked.product {G H : Net} (r : Ranked G) (s : Ranked H) : Ranked (G.prod H) where
  height p := r.height p.1 + s.height p.2
  step := by
    rintro (⟨e,v⟩|⟨u,e⟩) <;> simp [prod,r.step,s.step] <;> omega
  simple := by
    rintro (⟨e,x⟩|⟨x,e⟩) (⟨f,y⟩|⟨y,f⟩) he
    · have a := congrArg (fun p : (G.prod H).V × (G.prod H).V => p.1.1) he
      have b := congrArg (fun p : (G.prod H).V × (G.prod H).V => p.2.1) he
      have c := congrArg (fun p : (G.prod H).V × (G.prod H).V => p.1.2) he
      exact congrArg Sum.inl (Prod.ext (r.simple (Prod.ext a b)) c)
    · have a : x=H.src f := congrArg (fun p : (G.prod H).V × (G.prod H).V => p.1.2) he
      have b : x=H.dst f := congrArg (fun p : (G.prod H).V × (G.prod H).V => p.2.2) he
      exact False.elim (s.loopless f (a.symm.trans b))
    · have a : H.src e=y := congrArg (fun p : (G.prod H).V × (G.prod H).V => p.1.2) he
      have b : H.dst e=y := congrArg (fun p : (G.prod H).V × (G.prod H).V => p.2.2) he
      exact False.elim (s.loopless e (a.trans b.symm))
    · have a := congrArg (fun p : (G.prod H).V × (G.prod H).V => p.1.2) he
      have b := congrArg (fun p : (G.prod H).V × (G.prod H).V => p.2.2) he
      have c := congrArg (fun p : (G.prod H).V × (G.prod H).V => p.1.1) he
      exact congrArg Sum.inr (Prod.ext c (s.simple (Prod.ext a b)))

abbrev rectRank (a b) := (pathRank a).product (pathRank b)
abbrev boxRank (a b c) := (rectRank a b).product (pathRank c)

theorem rect_on_iff (a b) (s : (rect a b).V→Bool) :
    (rect a b).On s ↔ ((rect a b).keptGraph (rectRank a b).loopless s).IsAcyclic :=
  on_iff_acyclic _ _ (rectRank a b).key_injective s

theorem box_on_iff (a b c) (s : (box a b c).V→Bool) :
    (box a b c).On s ↔ ((box a b c).keptGraph (boxRank a b c).loopless s).IsAcyclic :=
  on_iff_acyclic _ _ (boxRank a b c).key_injective s

end GridForest.Net
