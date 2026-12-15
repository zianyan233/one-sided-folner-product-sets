STATUS: SOLVED

## Source and conclusion

Bryna Kra, Joel Moreira, Florian K. Richter and Donald Robertson, [*Infinite sumsets in sets with positive density*](https://doi.org/10.1090/jams/1030), JAMS **37** (2024), 637–682, §8.3, [Question 8.8](https://par.nsf.gov/servlets/purl/10501685#page=44). [Exact statement and search record](TARGET.md).

For every countably infinite amenable group, (8.1) and (8.2) together suffice by [Moreira–Richter–Robertson, Theorem 1.3](https://doi.org/10.4007/annals.2019.189.2.4). For a fixed such group, (8.1) alone and (8.2) alone each suffice exactly when the FC-centre has finite index. At infinite index each fails even at density one. With neither requirement there is no guarantee. Finite groups fail even with both conditions.

Suggested repository slug is `one-sided-folner-product-sets`.

## Verification

* [Proof](paper/main.pdf) and [source](paper/main.tex). Section 2 gives a direct finitary permutation example. Sections 3–4 give the classification and the sharp density factor, crediting prior work on the density comparison.
* [Independent adversarial AI referee report](REVIEW.md) found zero unresolved mathematical gaps. No human peer review or absolute priority claim is implied.
* [Exact Python replay](verification/verify.log) passed all 380,628 unordered pair checks in six blocks, support checks through block 10,000 and the finite-index tests.
* [Lean 4.35.0 build and audit](lean/build.log) passed with zero errors and zero proof placeholders. Each of nine audited results depends only on `propext`, `Classical.choice` and `Quot.sound`. The published two-sided result enters the positive direction as an explicit argument. The negative direction and the concrete group counterexample are unconditional. The paper proves sharpness separately.

Run from the repository root. The cache command is for a fresh checkout.

```sh
python3 -B verification/verify.py > /tmp/one-sided-folner-replay.log
diff -u verification/verify.log /tmp/one-sided-folner-replay.log
./lean/locked.sh exe cache get Mathlib.GroupTheory.CosetCover Mathlib.Tactic.Group
./lean/verify.sh
(cd paper && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The literature search through 15 December 2026 found no previous solution of Question 8.8. The supplied 122-repository list and available lane targets showed no duplicate. Lanes 01–06 and 11–12 had no local target files to compare.
