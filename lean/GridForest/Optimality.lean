import GridForest.Boundary
import GridForest.Period

namespace GridForest

def value (t : Table) (f : State → Nat) : Nat :=
  t.foldr (fun e n => max (e.2 + f e.1) n) 0

@[simp] theorem value_nil (f : State → Nat) : value [] f = 0 := rfl
@[simp] theorem value_cons (e : Entry) (t : Table) (f : State → Nat) :
    value (e::t) f = max (e.2 + f e.1) (value t f) := rfl

private theorem merge_value (e : Entry) (l : Table) (f : State → Nat) :
    value (combine e l) f = value (e::l) f := by
  obtain ⟨s,n⟩ := e
  cases l with
  | nil => rfl
  | cons v l =>
    obtain ⟨r,m⟩ := v
    by_cases eq : s=r
    · subst r; simp [combine]; omega
    · simp [combine,eq]

private theorem merge_all (t : Table) (f) : value (t.foldr combine []) f = value t f := by
  induction t with
  | nil => rfl
  | cons e t ih => simp only [List.foldr_cons,merge_value,value_cons,ih]

private theorem perm_value {t u : Table} (h : t.Perm u) (f) : value t f = value u f := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp [ih]
  | swap a b l => simp; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem compact_value (t : Table) (f) : value (compact t) f = value t f := by
  unfold compact
  rw [merge_all]
  exact perm_value (List.mergeSort_perm ..) _

private theorem append_value (t u : Table) (f) : value (t++u) f = max (value t f) (value u f) := by
  induction t with
  | nil => simp
  | cons e t ih => simp [ih]

theorem step_value (w i : Nat) (t : Table) (f) :
    value (step w i t) f = value t (fun s => value (choices w i s) f) := by
  rw [step,compact_value]
  induction t with
  | nil => rfl
  | cons e t ih =>
    simp only [rawStep, List.flatMap_cons, append_value] at ih ⊢
    rw [ih]
    simp only [value_cons]
    congr 1
    by_cases h : (Board.names e.1 w i).Nodup
    all_goals
      simp [choices,Board.names] at h ⊢
      simp [h] <;> omega

def tailValue (w : Nat) : List Nat → State → Nat
  | [], _ => 0
  | i::rest,s => value (choices w i s) (tailValue w rest)

/-- Optimize directly over induced subgraphs. Keeping a site creates the actual
vertex and every edge to a previously retained unit neighbor. No partition or
score table occurs in this specification. -/
noncomputable def graphValue (w : Nat) : List Nat → Board → Nat
  | [],_ => 0
  | i::rest,a => by
      classical
      exact if (a.keep w i).graph.Forest then
        max (graphValue w rest (a.skip i)) (1+graphValue w rest (a.keep w i))
      else graphValue w rest (a.skip i)

theorem graphValue_eq (w : Nat) (sites : List Nat) (a : Board) (s : State)
    (rep : a.Represents s) (hf : a.graph.Forest) : graphValue w sites a = tailValue w sites s := by
  classical
  induction sites generalizing s a with
  | nil => rfl
  | cons i l ih =>
    have hs := ih _ _ (a.skip_rep rep i) hf
    by_cases h : (a.keep w i).graph.Forest
    · have legally := (a.legal_keep rep w i hf).mp h
      have hk := ih _ _ (a.keep_rep rep w i) h
      simp only [graphValue,if_pos h,hs,hk,tailValue,choices,Board.names] at *
      simp [legally,Board.names] at *
    · have bad := mt (a.legal_keep rep w i hf).mpr h
      simp only [graphValue,if_neg h,hs,tailValue,choices,Board.names] at *
      simp [bad] 

def schedule (w h : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => schedule w h k ++ List.range (w*h)

noncomputable def forestNumber (w h k : Nat) :=
  graphValue w (schedule w h k) (Board.empty (w*h))

private theorem fold_value (w : Nat) (sites : List Nat) (t : Table) (f : State → Nat) :
    value (sites.foldl (fun u i => step w i u) t) f =
    value t (sites.foldr (fun i g s => value (choices w i s) g) f) := by
  induction sites generalizing t with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons,ih,step_value]; rfl

private theorem fold_schedule (w h k : Nat) :
    (schedule w h k).foldl (fun u i => step w i u) (initial w h) = scores w h k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [schedule,List.foldl_append,ih,scores,layer]

private theorem fold_tail (w : Nat) (sites : List Nat) :
    sites.foldr (fun i g s => value (choices w i s) g) (fun _ => 0) = tailValue w sites := by
  induction sites with
  | nil => rfl
  | cons i l ih => rw [List.foldr_cons,ih]; rfl

private theorem top_aux (t : Table) (z : Nat) :
    t.foldl (fun n e => max n e.2) z = max z (value t (fun _ => 0)) := by
  induction t generalizing z with
  | nil => simp
  | cons e t ih => simp [ih]

theorem forestNumber_eq (w h k : Nat) : forestNumber w h k = answer w h k := by
  rw [forestNumber,graphValue_eq _ _ _ _ (Board.empty_rep _) Net.empty_forest]
  have H := fold_value w (schedule w h k) (initial w h) (fun _ => 0)
  rw [fold_schedule,fold_tail] at H
  simpa [initial,answer,top,top_aux] using H.symm

end GridForest
