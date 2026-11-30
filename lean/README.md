# Lean proofs for *Maximum induced forests in finite grid boxes*

Formal companion to the paper by **FrogBishop**. The public statements use the paper's convention that side lengths count vertices. The proof library covers each numbered theorem, lemma, proposition and corollary, the edge-count identity, the three-fifths construction, the stated limits and the appendix witness.

## Build and audit

With elan installed, run these commands in the directory containing this README and `lean-toolchain`.

```sh
lake exe cache get Mathlib.Tactic Mathlib.Combinatorics.SimpleGraph.Acyclic Mathlib.Combinatorics.SimpleGraph.Prod Mathlib.Combinatorics.SimpleGraph.Hasse
lake build
lake env lean Audit.lean
```

`lean-toolchain` selects Lean 4.19.0. The manifest locks mathlib to revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` and records its transitive dependencies. The first command downloads compiled mathlib modules. The first build computes the strip certificates from scratch.

## From the paper to the declarations

The principal statements are grouped in the `GridForest.Paper` namespace. [Public theorem statements](GridForest/Paper.lean)

| Paper result | Declaration | Proof source |
| --- | --- | --- |
| Theorem 2.1, upper bound from all six faces | `Paper.sixFaceUpper` | [Face incidence count](GridForest/Faces.lean) |
| Equation (1), exact edge-count identity with components and deleted edges | `Net.six_face_identity` | [Euler identity](GridForest/Euler.lean) |
| Equation (2) and Corollary 2.2 | `Paper.planarLower`, `Paper.explicitUpper`, `Net.cube_upper` | [Rectangle perimeter and cube bound](GridForest/RectBound.lean) |
| Constructive bulk bound and the example 2458 ≤ F₃(16,16,16) ≤ 2519 | `Paper.threeFifths`, `Paper.example16` | [Five residue classes and averaging](GridForest/Bulk.lean) |
| Theorem 3.1, 3 × 3 and 3 × 4 strips | `Paper.box33Period`, `Paper.box33Initial`, `Paper.box34` | [Finite-to-infinite deduction](GridForest/Strips.lean) |
| Theorem 3.2, width eight and width ten, including short exceptions | `Paper.rect8`, `Paper.rect10`, `Paper.rect10Short` | [Transfer proofs](GridForest/Strips.lean) |
| Lemma 3.3, translation of the entire score vector | `GridForest.full_vector_period` | [Period induction](GridForest/Period.lean) |
| Proposition 4.1, F₃(4,4,2t) = 20t | `Paper.fourColumns` | [Column construction and cube partition](GridForest/Columns.lean) |
| Equation (7) and Corollary 4.2, including both optimum counts | `Net.enlargement`, `Paper.rectangularFamily` | [Subdivision](GridForest/Enlargement.lean) and [width-ten base case](GridForest/ProductNumbering.lean) |
| Density 29/45, density 23/36 and the unrestricted 3/5 limit | `Paper.strip33_density`, `Paper.strip34_density`, `Paper.growing_boxes` | [Limits](GridForest/Limits.lean) |
| Section 5, 0 ≤ liminf bₛ ≤ limsup bₛ ≤ 1/5 | `Paper.surface_limits` | [Normalized surface term](GridForest/Limits.lean) |
| Appendix, initial scores, a 32-vertex optimal forest, and layer counts 9, 7, 7, 9 | `GridForest.certificate8`, `certificate10`, `certificate33`, `certificate34`, `Appendix.witness_forest`, `witness_count`, `witness_layers`, `witness_optimal` | [Certificate data](GridForest/Certificates.lean) and [explicit witness](GridForest/Appendix.lean) |

Short names in the table are relative to `GridForest`. The convergence question posed at the end of the paper remains open.

## How the graph and the computation are connected

`Net.rectMaximum_eq_mathlib` and `Net.boxMaximum_eq_mathlib` identify the formal maximum with the supremum over vertex masks whose induced subgraph in the Cartesian product of mathlib's `SimpleGraph.pathGraph` graphs satisfies `SimpleGraph.IsAcyclic`. Internal definitions `Net.path n`, `Net.rect a b`, and `Net.box a b c` count unit intervals. The public functions `Paper.F₂` and `Paper.F₃` take side lengths in vertices. [Correspondence with mathlib](GridForest/Induced.lean)

The incidence representation characterizes a forest by the ability to prescribe arbitrary Boolean differences across its edges. The equivalence with acyclicity follows by isolating an edge with a cut and combining such cuts. The boundary proof tracks the graph created by a site insertion, proves the exact condition for its new edges to create a cycle, and identifies the resulting graph with the coordinate grid in raster order. [Incidence criterion](GridForest/Acyclic.lean) · [Boundary invariant](GridForest/Boundary.lean) · [Coordinate correspondence](GridForest/Numbering.lean)

Lean enumerates the skip and keep transitions from the empty graph. At the two certificate layers it compares the complete canonical lists of states and scores and checks the finite maxima. State names in Lean are the first occupied slot of each component plus one. The Python verifier uses consecutive component numbers. Both encode the same partition. The Lean code reads no Python files or stored score vectors. The separate table lemmas prove preservation of statewise best scores and uniqueness of the keys. [Machine](GridForest/Machine.lean) · [Table invariants](GridForest/Table.lean)

## Trust of the finite computations

The four large finite checks use `native_decide`. In Lean 4.19.0 their transitive axiom report includes `Lean.ofReduceBool`, which trusts the native evaluator for these closed Boolean calculations. The strip formulas and the rectangle family derived from the width-ten base case therefore inherit this dependency. The semantic correctness of the frontier algorithm, its period induction, the geometric bounds, the four-column construction, the general enlargement lemma, and the feasibility and size of the appendix witness are proved without it.

`Audit.lean` computes the transitive axiom list of each listed result and fails if it finds a dependency outside its allowlist. The standard logical axioms permitted by the audit are `propext`, `Quot.sound` and `Classical.choice`. Only the specified computational results may additionally use `Lean.ofReduceBool`. [Executable axiom audit](Audit.lean)
