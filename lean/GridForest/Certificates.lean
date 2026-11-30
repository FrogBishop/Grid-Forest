import GridForest.Machine

namespace GridForest

/-- Both endpoint vectors are recomputed. The input contains only the published finite maxima. -/
def certificate (w h r p gain states : Nat) (values : List Nat) : Bool :=
  let t := scores w h r
  let (u, xs) := runLog w h (r+p)
  t.length == states && u == shift gain t && xs == values.reverse

theorem certificate8 :
    certificate 8 1 13 3 17 835 [8,12,18,24,30,35,41,46,52,58,63,69,75,80,86,92] = true := by
  native_decide

theorem certificate10 :
    certificate 10 1 13 2 14 5798 [10,15,23,30,37,44,51,58,65,72,79,86,93,100,107] = true := by
  native_decide

theorem certificate33 :
    certificate 3 3 4 10 58 1038 [7,12,18,24,30,35,41,47,53,59,65,70,76,82] = true := by
  native_decide

theorem certificate34 :
    certificate 3 4 10 3 23 13862 [9,16,24,32,39,47,55,62,70,78,85,93,101] = true := by
  native_decide

end GridForest
