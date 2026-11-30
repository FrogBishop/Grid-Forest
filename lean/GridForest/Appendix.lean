import GridForest.Paper

namespace GridForest.Appendix
open GridForest.Net GridForest.Paper

abbrev graph := box 2 3 3

def address (p : graph.V) := p.1.1.val + 3*p.1.2.val + 12*p.2.val

/-- Rows are indexed first by z, then by y. Bit x is read from left to right
in the paper, and is the x-th least significant bit of the numeral here. -/
def rowMasks : List Nat := [7,5,6,5,5,2,5,3,3,5,2,5,5,6,5,7]
def chosen (p : graph.V) := (rowMasks[4*p.2.val+p.1.2.val]?.getD 0).testBit p.1.1.val

def edgeID (e : graph.E) : Nat :=
  3*address (graph.src e) +
    match e with
    | .inl (.inl _,_) => 0
    | .inl (.inr _,_) => 1
    | .inr _ => 2

/-- Each route is the list of successive undirected edge IDs to its tree's root. -/
private def routes : List (List Nat) := [
  [],
  [0],
  [3,0],
  [1],
  [],
  [7,3,0],
  [],
  [21,16,7,3,0],
  [16,7,3,0],
  [],
  [],
  [25,16,7,3,0],
  [2],
  [],
  [8,3,0],
  [],
  [],
  [],
  [55,29],
  [],
  [26,16,7,3,0],
  [29],
  [63,29],
  [],
  [38,2],
  [72,38,2],
  [],
  [73,38,2],
  [],
  [89,124,133,138,135,101,65,29],
  [],
  [],
  [],
  [65,29],
  [],
  [107,138,135,101,65,29],
  [74,38,2],
  [],
  [115,124,133,138,135,101,65,29],
  [],
  [120,124,133,138,135,101,65,29],
  [124,133,138,135,101,65,29],
  [127,101,65,29],
  [],
  [133,138,135,101,65,29],
  [101,65,29],
  [135,101,65,29],
  [138,135,101,65,29]]
private def route (p : graph.V) := routes[address p]?.getD []

attribute [local instance] Fintype.decidableForallFintype Fintype.decidableExistsFintype
set_option maxRecDepth 25000 in
private lemma distinctIDs : Function.Injective edgeID := by
  rintro (⟨(⟨i,y⟩|⟨x,j⟩),z⟩|⟨⟨x,y⟩,k⟩) (⟨(⟨i',y'⟩|⟨x',j'⟩),z'⟩|⟨⟨x',y'⟩,k'⟩) h
  all_goals
    simp [edgeID,address,graph,box,rect,prod,path,Prod.ext_iff,Fin.ext_iff] at *
    omega

set_option maxRecDepth 25000 in
private theorem routes_valid : ∀ e : graph.E, chosen (graph.src e) = true → chosen (graph.dst e) = true →
    route (graph.src e) = edgeID e :: route (graph.dst e) ∨
    route (graph.dst e) = edgeID e :: route (graph.src e) := by decide

theorem witness_forest : graph.On chosen := by
  classical
  intro tag
  let bit := Function.extend edgeID tag (fun _ => false)
  let paint (v : graph.V) := (route v).foldr (fun i color => xor (bit i) color) false
  refine ⟨paint,fun e u v => ?_⟩
  rcases routes_valid e u v with h|h
  · unfold paint
    rw [h,List.foldr_cons,show bit (edgeID e) = tag e from distinctIDs.extend_apply ..]
    generalize (route (graph.dst e)).foldr _ false = c
    cases c <;> cases tag e <;> rfl
  · unfold paint
    rw [h,List.foldr_cons,show bit (edgeID e) = tag e from distinctIDs.extend_apply ..]
    generalize (route (graph.src e)).foldr _ false = c
    cases c <;> cases tag e <;> rfl

theorem witness_count : count chosen=32 := by decide
theorem witness_layers : (List.finRange 4).map (fun z => count (fun p : (rect 2 3).V =>
    chosen (p,z))) = [9,7,7,9] := by decide
theorem witness_optimal : count chosen=F₃ 3 4 4 := by rw [witness_count,box34 4 (by decide)]

end GridForest.Appendix
