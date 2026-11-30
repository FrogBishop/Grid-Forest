import GridForest.Optimality

namespace GridForest

def covers (t : Table) (s : State) (n : Nat) := ∃ k,(s,k) ∈ t ∧ n≤k
private theorem covers_cons (p : Entry) (t : Table) (s : State) (n : Nat) :
    covers (p::t) s n ↔ (s=p.1 ∧ n≤p.2) ∨ covers t s n := by
  rcases p with ⟨q,m⟩
  simp only [covers,List.mem_cons,Prod.mk.injEq]
  constructor
  · rintro ⟨k,h,hk⟩
    rcases h with ⟨rfl,rfl⟩|h
    · exact Or.inl ⟨rfl,hk⟩
    · exact Or.inr ⟨k,h,hk⟩
  · rintro (⟨rfl,h⟩|⟨k,h,j⟩)
    · exact ⟨m,Or.inl ⟨rfl,rfl⟩,h⟩
    · exact ⟨k,Or.inr h,j⟩

private theorem combine_covers (p : Entry) (t : Table) (s : State) (n : Nat) :
    covers (combine p t) s n ↔ covers (p::t) s n := by
  cases t with
  | nil => rfl
  | cons q t =>
    by_cases h : p.1=q.1
    · simp [combine,h,covers_cons,le_max_iff]
      tauto
    · simp [combine,h]

private theorem fold_covers (t : Table) (s : State) (n : Nat) :
    covers (t.foldr combine []) s n ↔ covers t s n := by
  induction t with
  | nil => rfl
  | cons q t ih => simp only [List.foldr_cons,combine_covers,covers_cons,ih]

theorem compact_covers (t : Table) (s : State) (n : Nat) :
    covers (compact t) s n ↔ covers t s n := by
  rw [compact,fold_covers]
  simp only [covers,List.mem_mergeSort]

private theorem fold_mem {t : Table} {p : Entry} (h : p∈t.foldr combine []) :
    ∃ q∈t,q.1=p.1 := by
  have H : covers (t.foldr combine []) p.1 0 := ⟨p.2,by simpa using h,by omega⟩
  obtain ⟨v,hv,_⟩ := (fold_covers ..).mp H
  exact ⟨(_,v),hv,rfl⟩

private theorem strict_fold (t : Table) (h : t.Pairwise (fun a b => (compare a.1 b.1).isLE=true)) :
    (t.foldr combine []).Pairwise (fun a b => compare a.1 b.1 = .lt) := by
  induction t with
  | nil => simp
  | cons p t ih =>
    obtain ⟨hp,ht⟩ := List.pairwise_cons.mp h
    have htail := ih ht
    simp only [List.foldr_cons]
    generalize eq : t.foldr combine [] = rest at *
    cases rest with
    | nil => simp [combine]
    | cons q tail =>
      obtain ⟨hq,ht'⟩ := List.pairwise_cons.mp htail
      have mp : q∈t.foldr combine [] := eq ▸ List.mem_cons_self
      obtain ⟨v,hv,he⟩ := fold_mem mp
      have le : (compare p.1 q.1).isLE = true := he ▸ hp v hv
      by_cases same : p.1=q.1
      · simp only [combine,if_pos same,List.pairwise_cons]
        exact ⟨fun v hh => same ▸ hq v hh,ht'⟩
      · have lt : compare p.1 q.1 = .lt := by
          rcases Ordering.isLE_iff_eq_lt_or_eq_eq.mp le with h|h
          · exact h
          · exact (same (Std.LawfulEqOrd.eq_of_compare h)).elim
        simp only [combine,if_neg same,List.pairwise_cons]
        exact ⟨fun v hh => by rcases List.mem_cons.mp hh with rfl|j; exact lt; exact Std.TransCmp.lt_trans lt (hq _ j),
          hq,ht'⟩

theorem compact_keys_nodup (t : Table) : ((compact t).map Prod.fst).Nodup := by
  have sorted := List.sorted_mergeSort (le:=fun a b : Entry => (compare a.1 b.1).isLE)
    (fun _ _ _ h j => Std.TransOrd.isLE_trans h j)
    (fun a b => by
      rw [Bool.or_eq_true]
      cases h : compare a.1 b.1 with
      | lt => exact Or.inl (Ordering.isLE_of_eq_lt h)
      | eq => exact Or.inl (Ordering.isLE_of_eq_eq h)
      | gt => exact Or.inr (Ordering.isLE_of_eq_lt (Std.OrientedCmp.lt_of_gt h))) t
  have strict := strict_fold _ sorted
  apply List.pairwise_map.mpr
  apply strict.imp
  intro a b h eq
  change a.1=b.1 at eq
  have self : compare b.1 b.1 = .eq := (Std.compare_eq_iff_eq (cmp := compare)).mpr rfl
  rw [eq,self] at h
  contradiction

private theorem fold_keys_nodup (w : Nat) (sites : List Nat) (t : Table)
    (h : (t.map Prod.fst).Nodup) :
    ((sites.foldl (fun a i => step w i a) t).map Prod.fst).Nodup := by
  induction sites generalizing t with
  | nil => exact h
  | cons i l ih => exact ih _ (compact_keys_nodup _)

theorem scores_keys_nodup (w h k : Nat) : ((scores w h k).map Prod.fst).Nodup := by
  induction k with
  | zero => simp [scores,initial]
  | succ k ih => exact fold_keys_nodup _ _ _ ih

end GridForest
