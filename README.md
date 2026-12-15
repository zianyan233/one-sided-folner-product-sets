# One-sided Følner density and infinite product sets

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25223797.svg)](https://doi.org/10.5281/zenodo.25223797)

Yuanhongde Wang · 15 December 2026 · [Paper](paper/main.pdf) · [TeX](paper/main.tex) · [Lean](lean/OneSided.lean) · [Independent AI review](REVIEW.md)

**Both sides are needed for a guarantee valid in every countably infinite amenable group.** For a fixed such group, either side alone works exactly when the subgroup of elements with finite conjugacy class has finite index.

**Problem Source:** This answers [Question 8.8](https://par.nsf.gov/servlets/purl/10501685#page=44) of Kra, Moreira, Richter and Robertson, *Infinite sumsets in sets with positive density*, JAMS **37** (2024), 637–682. [Source and literature check](TARGET.md) · [DOI](https://doi.org/10.1090/jams/1030)

## Result

Write $H=\mathrm{FC}(G)$ and $m=[G:H]$. The question asks when every set $A$ with positive upper density along the specified sequence contains $BC=\{bc:b\in B,\ c\in C\}$ for two infinite sets. Each entry below concerns **all** sequences satisfying the indicated hypotheses.

| Assumptions on the sequence | $m$ finite | $m$ infinite |
| --- | --- | --- |
| Both (8.1) and (8.2) | Yes | Yes |
| (8.1) alone, right Følner | Yes | No, even at density one |
| (8.2) alone, left Følner | Yes | No, even at density one |
| Neither required | No | No |

For finite groups, the constant sequence $G$ and $A=G$ satisfy both conditions at density one, and infinite factors cannot exist.

At infinite index, start with **any** sequence of finite sets. Right translates can be chosen so that their union $A$ meets each left $H$-coset in a finite set and has only finitely many pairs $x,xd\in A$ for each $d\notin H$. If $BC\subseteq A$ and $B$ is infinite, fixing $c\in C$ forces $c^{-1}C\subseteq H$. A row $bC$ is then trapped in a single coset. Taking the original sequence left Følner gives a density-one counterexample, and inversion gives the other side. Section 2 gives an explicit example on finitary permutations.

At finite index, adjoining the right translates by a transversal gives a two-sided Følner sequence and retains at least $1/m$ of the original upper density. [Moreira, Richter and Robertson, Theorem 1.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v189-n2-p04-s.pdf#page=3) then gives the rectangle. The optimal loss is related to [Solecki, Theorem 5.1](https://doi.org/10.1007/s00039-005-0505-z), whose part (ii) already supplies a sharpness example.

## Reproduction

Run the commands from the repository root. The Python check uses the standard library.

```sh
python3 -B verification/verify.py > /tmp/one-sided-folner-replay.log
diff -u verification/verify.log /tmp/one-sided-folner-replay.log
```

The [script](verification/verify.py) checks the support inequalities through 10,000 blocks and every unordered pair in the first six permutation blocks. It also tests the loss inclusions and the density factor for an index-three example in $\mathbb Z^3\rtimes C_3$, where the action cycles coordinates. These finite checks complement the infinite proofs. [Expected output](verification/verify.log)

### Lean 4 and Mathlib

The pinned project uses Lean 4.33.1 and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. With Elan installed, fetch the required cache on first use, then build and print the axiom audit.

```sh
cd lean
lake exe cache get Mathlib.GroupTheory.CosetCover Mathlib.GroupTheory.Subgroup.Centralizer Mathlib.Algebra.Group.Conj Mathlib.Tactic.Group
lake build OneSided
lake env lean OneSided.lean
```

The source contains nine axiom probes. The positive implication explicitly assumes the published two-sided theorem; no axiom for it is added.

| Declaration in `OneSided` | Scope |
| --- | --- |
| `place`, `blocks`, `obstruction` | Coset avoidance, recursive placement and exclusion of infinite rectangles for arbitrary finite shapes |
| `left_fails`, `side_iff` | Counterexample transfer to left sequences and the equivalence under inversion |
| `left_suffices`, `classification` | Finite-index transfer and the full dichotomy, with the published two-sided theorem as an explicit input |
| `Example.counterexample` | Countably infinite finitary permutation group, two-sided Følner witness and both failures, independently of the published theorem |
| `neither`, `finite_case` | No assumptions and the finite-group boundary |

For a nonempty finite term $F_n$, translation is bijective, so the size of `lost` equals the denominator minus the overlap numerator. Requiring $k\,|\mathrm{lost}|\le |F_n|$ eventually for each natural $k$ is equivalent to the overlap ratio tending to one. The predicate `Positive` requires $|F_n|\le k|A\cap F_n|$ arbitrarily late for some fixed $k$. This is equivalent to positive limsup by taking a positive reciprocal strictly below it.

The two-sided theorem is a hypothesis named `mrr` in the positive implication. The Lean counterexample uses the trivial FC-centre of the finitary permutation group. The direct swap formula of Section 2 and the optimality argument of Corollary 3 are proved in the paper.

### Typesetting

```sh
cd paper
pdflatex -halt-on-error -interaction=nonstopmode main.tex
pdflatex -halt-on-error -interaction=nonstopmode main.tex
```

This is an AI-assisted research preprint. The separate AI referee report does not establish publication priority. [Citation](CITATION.cff) · [MIT license](LICENSE)
