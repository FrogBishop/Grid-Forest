import GridForest.Optimality
import GridForest.Certificates

namespace GridForest

lemma choices_nonempty (w i : Nat) (s : State) : choices w i s ≠ [] := by
  by_cases h : (Board.names s w i).Nodup <;> unfold Board.names at h <;> simp [choices,h]

private lemma combine_ne_nil (e : Entry) (t : Table) : combine e t ≠ [] := by
  cases t with
  | nil => simp [combine]
  | cons f l => by_cases h : e.1 = f.1 <;> simp [combine,h]

private lemma compact_ne_nil {t : Table} (ht : t ≠ []) : compact t ≠ [] := by
  unfold compact
  generalize h : t.mergeSort _ = l
  cases l with
  | nil =>
    have he := (List.mergeSort_perm t (fun a b => (compare a.1 b.1).isLE)).length_eq
    rw [h] at he
    exact (ht (List.length_eq_zero_iff.mp (by simpa using he.symm))).elim
  | cons e l => exact combine_ne_nil _ _

private lemma step_nonempty {t : Table} (ht : t ≠ []) (w i : Nat) : step w i t ≠ [] := by
  apply compact_ne_nil
  cases t with
  | nil => contradiction
  | cons e l =>
    intro H
    have h := List.append_eq_nil_iff.mp H
    exact choices_nonempty w i e.1 (List.map_eq_nil_iff.mp h.1)

private lemma fold_nonempty (s : List Nat) {t : Table} (ht : t ≠ []) (w : Nat) :
    s.foldl (fun a i => step w i a) t ≠ [] := by
  induction s generalizing t with
  | nil => exact ht
  | cons i l ih => exact ih (step_nonempty ht _ _)

theorem scores_nonempty (w h k : Nat) : scores w h k ≠ [] := by
  induction k with
  | zero => simp [scores,initial]
  | succ k ih => exact fold_nonempty _ ih _

def curve8 (k : Nat) := (17*k+4)/3 + (if k=1 ∨ k=5 then 1 else 0)
def curve10 (k : Nat) := if k=1 then 10 else if k=2 then 15 else 7*k+2
def curve34 (k : Nat) := (23*k+4)/3
def initial33 : List Nat := [7,12,18,24,30,35,41,47,53,59]
def curve33 (k : Nat) := 58*((k-1)/10) + initial33[(k-1)%10]?.getD 0

private theorem from_check {w h r p g n : Nat} {vals : List Nat} (curve : Nat → Nat)
    (hp : 0 < p) (check : certificate w h r p g n vals = true)
    (tab : vals = (List.range (r+p)).map (fun i => curve (i+1)))
    (growth : ∀ k, r ≤ k → curve (k+p) = curve k + g)
    (k : Nat) (hk : 0 < k) : forestNumber w h k = curve k := by
  rw [forestNumber_eq]
  simp only [certificate,Bool.and_eq_true,beq_iff_eq] at check
  obtain ⟨⟨_,ha⟩,hb⟩ := check
  rw [runLog_table] at ha
  have valsMatch := runLog_values w h (r+p)
  rw [hb,List.reverse_reverse,tab] at valsMatch
  have small : ∀ i, i < r+p → answer w h (i+1) = curve (i+1) := by
    intro i hi
    exact (List.map_eq_map_iff.mp valsMatch i (List.mem_range.mpr hi)).symm
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hsmall : k ≤ r+p
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      exact small m (by omega)
    · let j := k-p
      have hj : r ≤ j := by dsimp [j]; omega
      have hjk : j+p = k := by dsimp [j]; omega
      have hrec := full_vector_period ha j hj
      have IH := ih j (by dsimp [j]; omega) (by dsimp [j]; omega)
      calc
        answer w h k = top (scores w h (j+p)) := by rw [hjk]; rfl
        _ = top (scores w h j) + g := by rw [hrec,top_shift g (scores_nonempty w h j)]
        _ = curve j + g := congrArg (· + g) IH
        _ = curve k := by rw [← growth j hj,hjk]

theorem width8 (k : Nat) (hk : 0<k) : forestNumber 8 1 k =
    (17*k+4)/3 + (if k=1 ∨ k=5 then 1 else 0) := by
  apply from_check curve8 (by decide) certificate8 (by decide) _ k hk
  intro n hn
  unfold curve8
  split_ifs <;> omega

theorem width10_all (k : Nat) (hk : 0<k) : forestNumber 10 1 k = curve10 k := by
  apply from_check curve10 (by decide) certificate10 (by decide) _ k hk
  intro n hn
  unfold curve10
  split_ifs <;> omega

theorem width10 {k : Nat} (hk : 3≤k) : forestNumber 10 1 k = 7*k+2 := by
  rw [width10_all _ (by omega)]
  simp [curve10,show k≠1 by omega,show k≠2 by omega]

theorem strip34 (k : Nat) (hk : 0<k) : forestNumber 3 4 k = (23*k+4)/3 := by
  apply from_check curve34 (by decide) certificate34 (by decide) _ k hk
  intro n _
  unfold curve34
  omega

theorem curve33_step (k : Nat) (hk : 0<k) : curve33 (k+10) = curve33 k + 58 := by
  unfold curve33
  rw [show (k+10-1)%10 = (k-1)%10 by omega]
  omega

theorem strip33_all (k : Nat) (hk : 0<k) : forestNumber 3 3 k = curve33 k := by
  apply from_check curve33 (by decide) certificate33 (by decide) _ k hk
  exact fun n h => curve33_step n (by omega)

theorem strip33_period (k : Nat) (hk : 0<k) :
    forestNumber 3 3 (k+10) = forestNumber 3 3 k + 58 := by
  rw [strip33_all _ (by omega), strip33_all _ hk, curve33_step _ hk]

theorem strip33_initial : (List.range 10).map (fun i => forestNumber 3 3 (i+1)) = initial33 := by
  calc
    _ = (List.range 10).map (fun i => curve33 (i+1)) :=
      List.map_eq_map_iff.mpr (fun i _ => strip33_all _ (by omega))
    _ = _ := by decide

end GridForest
