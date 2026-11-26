# Maximum induced forests in finite grid boxes

How many vertices can a rectangular grid or a three-dimensional box retain when every unit edge between retained vertices must remain and cycles are forbidden? This repository contains the [paper](main.pdf), its [LaTeX source](main.tex), and the data and code for the computer-assisted proofs. Side lengths count vertices. All boxes have open boundaries.

## Results

| Box | Maximum number of retained vertices |
| --- | --- |
| 3 × 4 × k | ⌊(23k + 4)/3⌋ for every k ≥ 1 |
| 3 × 3 × k | Adding 10 layers increases the optimum by 58 for every k ≥ 1. The first ten optima are 7, 12, 18, 24, 30, 35, 41, 47, 53 and 59. |
| 4 × 4 × 2t | 20t for every t ≥ 1 |
| 8 × k | ⌊(17k + 4)/3⌋, with one extra vertex at k = 1 and k = 5 |
| 10 × k | 7k + 2 for k ≥ 3. The values at k = 1 and k = 2 are 10 and 15. |

The paper also gives an upper bound for arbitrary boxes in terms of the decycling numbers of their six faces. For an s × s × s cube it gives the explicit upper bound ⌊(3s³ + s² + 4s − 5)/5⌋. The planar enlargement in the final construction produces optimal rectangles with both side lengths growing.

## Reproduce the computations

Run the verifier from the repository directory with Python 3.8 or later. It uses the standard library.

```sh
python verify.py
```

The program starts with an empty boundary for each cross-section. It checks every initial maximum through the later certificate layer, compares the reachable states at the two indicated layers, and checks the score difference at every state. The four comparisons cover 835, 5,798, 1,038 and 13,862 reachable states, respectively. The paper proves why a single full-vector identity extends to all later lengths.

[The certificate data](certificates.json) also contains a SHA-256 fingerprint for each earlier vector. To reproduce a fingerprint, sort states lexicographically as integer tuples. Encode each record as comma-separated decimal labels, an equals sign, the decimal score, and one line-feed byte. Hash the concatenation in ASCII.

To obtain an optimal set of coordinates for a narrow box, supply its dimensions.

```sh
python verify.py --witness 3 4 10
```

This example prints 78 followed by 78 zero-based triples. A rectangle takes two dimensions. The program checks coordinate bounds and all induced unit edges before printing. For general boxes the state space grows rapidly with the smallest cross-sectional area. The 4 × 4 × 2t family uses the explicit construction in the paper.

## Build the paper

Open [main.tex](main.tex) in TeXstudio and compile with pdfLaTeX twice to resolve references. The bibliography is embedded in the source and the layered construction uses the included [vector figure](four-columns.pdf). From a terminal with MiKTeX on its search path, the equivalent commands are

```sh
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
```

The author field is the empty `\author{}` declaration near the start of the source. Enter the author's name there and rebuild the PDF.
