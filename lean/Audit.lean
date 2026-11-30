import GridForest

/-! Print and check the transitive axioms of the public results. -/
open Lean Elab Command

run_cmd
  let kernelBase : List Name := [`propext, `Classical.choice, `Quot.sound]
  let usingEvaluation : List Name := [
    ``GridForest.Paper.box34,
    ``GridForest.Paper.box33Period,
    ``GridForest.Paper.box33Initial,
    ``GridForest.Paper.rect8,
    ``GridForest.Paper.rect10,
    ``GridForest.Paper.rect10Short,
    ``GridForest.Paper.rectangularFamily,
    ``GridForest.Paper.strip33_density,
    ``GridForest.Paper.strip34_density,
    ``GridForest.Appendix.witness_optimal]
  let theorems : List Name := [
    ``GridForest.Net.on_iff_acyclic,
    ``GridForest.numbered_maximum,
    ``GridForest.Net.six_face_identity,
    ``GridForest.Paper.sixFaceUpper,
    ``GridForest.Paper.explicitUpper,
    ``GridForest.Paper.threeFifths,
    ``GridForest.Paper.example16,
    ``GridForest.full_vector_period,
    ``GridForest.Paper.box34,
    ``GridForest.Paper.box33Period,
    ``GridForest.Paper.box33Initial,
    ``GridForest.Paper.rect8,
    ``GridForest.Paper.rect10,
    ``GridForest.Paper.rect10Short,
    ``GridForest.Paper.fourColumns,
    ``GridForest.Net.enlargement,
    ``GridForest.Paper.rectangularFamily,
    ``GridForest.Paper.strip33_density,
    ``GridForest.Paper.strip34_density,
    ``GridForest.Paper.growing_boxes,
    ``GridForest.Paper.surface_limits,
    ``GridForest.Appendix.witness_forest,
    ``GridForest.Appendix.witness_count,
    ``GridForest.Appendix.witness_optimal,
    ``GridForest.Net.rectMaximum_eq_mathlib,
    ``GridForest.Net.boxMaximum_eq_mathlib,
    ``GridForest.compact_covers,
    ``GridForest.scores_keys_nodup,
    ``GridForest.Paper.planarLower,
    ``GridForest.Appendix.witness_layers]
  for decl in theorems do
    let axioms ← Lean.collectAxioms decl
    let allowed := if decl ∈ usingEvaluation then `Lean.ofReduceBool :: kernelBase else kernelBase
    for ax in axioms do
      unless ax ∈ allowed do
        throwError "Unexpected axiom {ax} in {decl}"
    logInfo m!"{decl}: {axioms.toList}"
