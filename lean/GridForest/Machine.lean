import Std

/-! Executable frontier transition. Slots are in row-major order. Zero is vacant. -/
namespace GridForest

abbrev State := List Nat
abbrev Entry := State × Nat
abbrev Table := List Entry

/-- A component is named by the first boundary slot in which it occurs, plus one. -/
def rename (s : State) (v : Nat) : Nat := if v = 0 then 0 else s.idxOf v + 1

def canonical (s : State) : State := s.map (rename s)

def neighborSlots (w i : Nat) : List Nat :=
  [i] ++ (if i % w = 0 then [] else [i-1]) ++ (if w ≤ i then [i-w] else [])

def choices (w i : Nat) (s : State) : List Entry :=
  let ns := ((neighborSlots w i).map (fun j => s[j]?.getD 0)).filter (· != 0)
  let skip := canonical (s.set i 0)
  if ns.Nodup then
    let newLabel := s.sum + 1
    let keep := canonical ((s.map (fun j => if j ∈ ns then newLabel else j)).set i newLabel)
    [(skip,0),(keep,1)]
  else [(skip,0)]

def combine (e : Entry) : Table → Table
  | [] => [e]
  | f :: tail =>
    if e.1 = f.1 then (e.1, max e.2 f.2) :: tail else e :: f :: tail

def compact (t : Table) : Table :=
  (t.mergeSort (fun a b => (compare a.1 b.1).isLE)).foldr combine []

def rawStep (w i : Nat) (t : Table) : Table :=
  t.flatMap fun e => (choices w i e.1).map fun f => (f.1, e.2 + f.2)

def step (w i : Nat) (t : Table) : Table := compact (rawStep w i t)

def layer (w h : Nat) (t : Table) : Table :=
  (List.range (w*h)).foldl (fun acc i => step w i acc) t

def initial (w h : Nat) : Table := [(List.replicate (w*h) 0, 0)]

def scores (w h : Nat) : Nat → Table
  | 0 => initial w h
  | n+1 => layer w h (scores w h n)

def shift (g : Nat) (t : Table) : Table := t.map fun e => (e.1, e.2 + g)

def top (t : Table) : Nat := t.foldl (fun v e => max v e.2) 0

def answer (w h k : Nat) : Nat := top (scores w h k)

/-- The sequence of maxima is returned in reverse chronological order. -/
def runLog (w h : Nat) : Nat → Table × List Nat
  | 0 => (initial w h, [])
  | n+1 =>
    let (t, xs) := runLog w h n
    let u := layer w h t
    (u, top u :: xs)

end GridForest
