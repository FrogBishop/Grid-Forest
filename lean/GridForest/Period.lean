import GridForest.Machine

namespace GridForest

private theorem max_add (a b g : Nat) : max (a+g) (b+g) = max a b + g := by omega

private theorem combine_shift (g : Nat) (e : Entry) (t : Table) :
    combine (e.1, e.2+g) (shift g t) = shift g (combine e t) := by
  cases t with
  | nil => rfl
  | cons f t =>
    by_cases h : e.1 = f.1
    · simp [combine, shift, h, max_add]
    · simp [combine, shift, h]

theorem compact_shift (g : Nat) (t : Table) : compact (shift g t) = shift g (compact t) := by
  unfold compact
  have hs : (shift g t).mergeSort (fun a b => (compare a.1 b.1).isLE) =
      shift g (t.mergeSort (fun a b => (compare a.1 b.1).isLE)) := by
    unfold shift
    exact (List.map_mergeSort (l := t) (f := fun e : Entry => (e.1,e.2+g))
      (r := fun a b => (compare a.1 b.1).isLE)
      (s := fun a b => (compare a.1 b.1).isLE) (fun _ _ _ _ => rfl)).symm
  rw [hs]
  generalize t.mergeSort _ = l
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [shift, List.map_cons, List.foldr_cons] at ih ⊢
    rw [ih]
    exact combine_shift g e _

theorem step_shift (w i g : Nat) (t : Table) : step w i (shift g t) = shift g (step w i t) := by
  unfold step
  rw [← compact_shift]
  congr 1
  induction t with
  | nil => rfl
  | cons e t ih =>
    simp only [shift, rawStep, List.map_cons, List.flatMap_cons, List.map_append, List.map_map,
      Function.comp_def] at ih ⊢
    rw [ih]
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem slots_shift (w g : Nat) (slots : List Nat) (t : Table) :
    slots.foldl (fun a i => step w i a) (shift g t) =
    shift g (slots.foldl (fun a i => step w i a) t) := by
  induction slots generalizing t with
  | nil => rfl
  | cons i l ih => simp only [List.foldl_cons, step_shift, ih]

theorem layer_shift (w h g : Nat) (t : Table) :
    layer w h (shift g t) = shift g (layer w h t) := slots_shift .. 

/-- A single equality between complete score vectors propagates to every later layer. -/
theorem full_vector_period {w h r p g : Nat} (H : scores w h (r+p) = shift g (scores w h r))
    (j : Nat) (hj : r ≤ j) : scores w h (j+p) = shift g (scores w h j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction n with
  | zero => simpa using H
  | succ n ih =>
    rw [show r+(n+1)+p = (r+n+p)+1 by omega, scores, ih, layer_shift]
    rfl

private theorem top_from (g a : Nat) (t : Table) :
    (shift g t).foldl (fun v e => max v e.2) (a+g) =
    (t.foldl (fun v e => max v e.2) a) + g := by
  induction t generalizing a with
  | nil => rfl
  | cons e t ih =>
    simp only [shift, List.map_cons, List.foldl_cons]
    rw [max_add]
    exact ih _

theorem top_shift (g : Nat) {t : Table} (ht : t ≠ []) : top (shift g t) = top t + g := by
  cases t with
  | nil => contradiction
  | cons e t =>
    simp only [top, shift, List.map_cons, List.foldl_cons, Nat.zero_max]
    exact top_from g e.2 t

theorem runLog_table (w h k : Nat) : (runLog w h k).1 = scores w h k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runLog,scores,ih]

theorem runLog_values (w h k : Nat) :
    (runLog w h k).2.reverse = (List.range k).map (fun i => answer w h (i+1)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runLog, List.range_succ, ih, runLog_table, answer, scores]

end GridForest
