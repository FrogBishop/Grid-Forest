import GridForest.Euler
import GridForest.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Prod

namespace GridForest.Net

abbrev whole (G : Net) (r : Ranked G) := G.keptGraph r.loopless (fun _ => true)

theorem whole_adj {G : Net} {r : Ranked G} {x y : G.V} :
    (G.whole r).Adj x y ↔ ∃ e,G.src e=x ∧ G.dst e=y ∨ G.src e=y ∧ G.dst e=x := by
  change (∃ e,true=true ∧ true=true ∧ s(G.src e,G.dst e)=s(x,y)) ↔ _
  simp [Sym2.eq_iff]

theorem whole_path (n : Nat) : (path n).whole (pathRank n) = SimpleGraph.pathGraph (n+1) := by
  ext x y
  rw [whole_adj,SimpleGraph.pathGraph_adj]
  constructor
  · rintro ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (h|h)
    · exact ⟨⟨x.val,by have := y.isLt; omega⟩,Or.inl ⟨Fin.ext rfl,Fin.ext h⟩⟩
    · exact ⟨⟨y.val,by have := x.isLt; omega⟩,Or.inr ⟨Fin.ext rfl,Fin.ext h⟩⟩

theorem whole_product {G H : Net} (r : Ranked G) (s : Ranked H) :
    (G.prod H).whole (r.product s) = (G.whole r).boxProd (H.whole s) := by
  ext ⟨x,y⟩ ⟨u,v⟩
  rw [SimpleGraph.boxProd_adj,whole_adj,whole_adj,whole_adj]
  constructor
  · rintro ⟨(⟨e,z⟩|⟨z,e⟩),he⟩
    · left
      rcases he with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨⟨e,Or.inl ⟨congrArg Prod.fst a,congrArg Prod.fst b⟩⟩,
          (show z=y from congrArg Prod.snd a).symm.trans (show z=v from congrArg Prod.snd b)⟩
      · exact ⟨⟨e,Or.inr ⟨congrArg Prod.fst a,congrArg Prod.fst b⟩⟩,
          (show z=y from congrArg Prod.snd b).symm.trans (show z=v from congrArg Prod.snd a)⟩
    · right
      rcases he with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨⟨e,Or.inl ⟨congrArg Prod.snd a,congrArg Prod.snd b⟩⟩,
          (show z=x from congrArg Prod.fst a).symm.trans (show z=u from congrArg Prod.fst b)⟩
      · exact ⟨⟨e,Or.inr ⟨congrArg Prod.snd a,congrArg Prod.snd b⟩⟩,
          (show z=x from congrArg Prod.fst b).symm.trans (show z=u from congrArg Prod.fst a)⟩
  · rintro (⟨⟨e,h⟩,rfl⟩|⟨⟨e,h⟩,rfl⟩)
    · refine ⟨.inl (e,y),?_⟩
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [prod]
    · refine ⟨.inr (x,e),?_⟩
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [prod]

theorem on_iff_induce (G : Net) [Fintype G.E] (r : Ranked G) (s : G.V→Bool) :
    G.On s ↔ ((G.whole r).induce {v | s v=true}).IsAcyclic := by
  classical
  let R := G.restricted s
  letI : Fintype R.E := inferInstanceAs (Fintype {e : G.E // G.edgeMask s e=true})
  have loopless : R.Loopless := fun e h => r.loopless e.1 (congrArg Subtype.val h)
  have inj : Function.Injective R.key := by
    intro i j eq
    apply Subtype.ext
    apply r.key_injective
    rcases Sym2.eq_iff.mp eq with ⟨a,b⟩|⟨a,b⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩)
  have same : R.keptGraph loopless (fun _ => true) = ((G.whole r).induce {v | s v=true}) := by
    ext u v
    change (∃ e : R.E,true=true ∧ true=true ∧ R.key e=s(u,v)) ↔ (G.whole r).Adj u.1 v.1
    rw [whole_adj]
    constructor
    · rintro ⟨e,_,_,h⟩
      rcases Sym2.eq_iff.mp h with ⟨a,b⟩|⟨a,b⟩
      · exact ⟨e.1, Or.inl ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩⟩
      · exact ⟨e.1, Or.inr ⟨congrArg Subtype.val a,congrArg Subtype.val b⟩⟩
    · rintro ⟨e,h⟩
      rcases h with ⟨a,b⟩|⟨a,b⟩
      · have both : G.edgeMask s e=true := by simp [edgeMask,a,b,u.2,v.2]
        exact ⟨⟨e,both⟩,rfl,rfl,Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext a,Subtype.ext b⟩)⟩
      · have both : G.edgeMask s e=true := by simp [edgeMask,a,b,u.2,v.2]
        exact ⟨⟨e,both⟩,rfl,rfl,Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext a,Subtype.ext b⟩)⟩
  rw [←same,←on_iff_acyclic R loopless inj]
  constructor
  · intro h tag
    obtain ⟨c,hc⟩ := restrict_forest h tag
    exact ⟨c,fun e _ _ => hc e⟩
  · intro h tag
    obtain ⟨c,hc⟩ := h (fun e => tag e.1)
    refine ⟨fun v => if hv:s v then c ⟨v,hv⟩ else false,fun e a b => ?_⟩
    have both : G.edgeMask s e=true := Bool.and_eq_true_iff.mpr ⟨a,b⟩
    simpa only [dif_pos a,dif_pos b] using hc ⟨e,both⟩ rfl rfl

theorem rect_induced (a b) (s : (rect a b).V → Bool) :
    (rect a b).On s ↔ (((SimpleGraph.pathGraph (a+1)).boxProd (SimpleGraph.pathGraph (b+1))).induce
      {v | s v=true}).IsAcyclic := by
  rw [on_iff_induce _ (rectRank a b),whole_product,whole_path,whole_path]

theorem box_induced (a b c) (s : (box a b c).V → Bool) :
    (box a b c).On s ↔ ((((SimpleGraph.pathGraph (a+1)).boxProd (SimpleGraph.pathGraph (b+1))).boxProd
       (SimpleGraph.pathGraph (c+1))).induce {v | s v=true}).IsAcyclic := by
  rw [on_iff_induce _ (boxRank a b c),whole_product,whole_product,whole_path,whole_path,whole_path]

/-- Maximum induced forest order defined entirely using mathlib's induced subgraph. -/
noncomputable def libraryMaximum {V : Type} [Fintype V] (H : SimpleGraph V) : Nat := by
  classical
  exact Finset.univ.sup (fun s : V→Bool => if (H.induce {v | s v = true}).IsAcyclic then count s else 0)

theorem rectMaximum_eq_mathlib (a b : Nat) : (rect a b).maximum =
    libraryMaximum ((SimpleGraph.pathGraph (a+1)).boxProd (SimpleGraph.pathGraph (b+1))) := by
  classical
  unfold maximum libraryMaximum
  congr 1
  funext s
  exact if_congr (rect_induced a b s) rfl rfl

theorem boxMaximum_eq_mathlib (a b c : Nat) : (box a b c).maximum =
    libraryMaximum (((SimpleGraph.pathGraph (a+1)).boxProd (SimpleGraph.pathGraph (b+1))).boxProd
      (SimpleGraph.pathGraph (c+1))) := by
  classical
  unfold maximum libraryMaximum
  congr 1
  funext s
  exact if_congr (box_induced a b c s) rfl rfl

end GridForest.Net
