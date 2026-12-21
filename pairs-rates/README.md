# When Pairs Reveal Groups but Hide Rates

**DeepRoots · Working paper · v0.6 · 21 December 2026**

[Read the 20-page paper](paper.pdf) · [Check the numbers](#a-short-route-through-the-evidence) · [Check the proof](#independently-check-the-proof) · [Source checksums](SHA256SUMS)

This AI-assisted mathematical study has had internal checks and no external peer review. We make no claim of priority. The observation model consists of five random signs. The calculations concern an artificial experiment and have no calibration to historical data.

## A short route through the evidence

* For the pointwise classification see pp. 2–6. An outsider is a site whose source differs from the reference source. The two outsider sites may themselves share a source. For the distinction between a fourth product and a contrast see p. 7.
* For the difference between exact recovery and useful discrimination see pp. 8–12. There is a single hidden choice of one of two **known** laws, equally likely, for all independent draws. The four integer thresholds refer to optimal **average** error.
* For the two changes of assumptions and their separate proofs see pp. 13–16. For prior work, proof scope, the input table and references see pp. 17–20. The combination merits scrutiny. Priority is unresolved.

From the directory containing this README, with Python 3.11 or later and its standard library, run

```sh
python3 -IB check.py
```

This enumerates the worked examples and recomputes all eight adjacent-integer risk decisions. It reads the five parameter rows on p. 7, recomputes all 160 probabilities and compares them with the worked examples. It also checks the two count tables, the figure data, the displayed threshold bounds and the conditional error example against the sources. It does not parse PDF glyphs or check the prose proofs. At 9,501,627 observations of the single product, choose B at 5,033,400 or more positives. The B error lies between 0.050017508726084355 and 0.050017508726084356. The equal-prior average meets 5%.

For the full machine-readable outputs use `python3 -IB examples.py` and `python3 -IB endpoints.py`. They write JSON to standard output. These are the expected SHA-256 values for the UTF-8 output with LF endings, including its last newline.

| Output | SHA-256 |
| --- | --- |
| 26 example laws and moment checks | `3560916177ad48b53a2e3a1de53662a16c09e2d71d9e9ca195726ea075180282` |
| Four integer crossings, bounds and run parameters | `b624acda9f09405c5cc26df6eab071d01b187e3bf75069db12d2087455cb18d1` |

[examples.py](examples.py) uses exact rational arithmetic to sum the primitive choices, including when reversal errors are correlated. [endpoints.py](endpoints.py) starts with the A and B cell counts in [Three/Cells.lean](Three/Cells.lean). It uses integer interval arithmetic, a binomial tail calculation for the product and a periodized Fourier calculation for the vector. The text on pp. 11–12 justifies the bounds and states the truncations. Neither step uses random draws. The programs check these particular inputs.

## Independently check the proof

This step needs Git, the Lean 4.28.0 toolchain with `leanchecker` and built package checkouts matching all nine entries of [lake-manifest.json](lake-manifest.json). The expected mathlib commit is `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. With those local dependencies in place, run

```sh
python3 -IB build.py --packages /path/to/the/built/.lake/packages
```

Use the directory that contains `mathlib` and its siblings. The default is `.lake/packages` here. For a fresh dependency installation, a normal `lake build` in a separate copy with the included toolchain and manifest is an option. That preparation can access the network and can take substantial time. It is separate from the offline check. Do not update the manifest. The companion does not distribute third-party sources or compiled objects.

[build.py](build.py) checks revisions and tracked package changes, copies the project sources into a fresh directory, compiles all 28 modules and runs [Audit.lean](Audit.lean). It checks the axioms of 30 named results and audits the transitive dependencies of 762 local declarations. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. An independent kernel pass uses `leanchecker --fresh -v Three`. A successful full run ends with “Clean build, contract checks, transitive audit and fresh kernel replay passed.” The cached dependency objects, toolchain and machine are trusted. The audit does not rebuild mathlib.

| Statement | Entry points inside namespace `Three` |
| --- | --- |
| Physical instrument and primitive law | `Instrument.valid_use`, `Instrument.decode`, `Draw.experiment_eq`, `probability` |
| Grouping and all four rate criteria | `groups`, `identification`, `alternatives` |
| Which additional moments suffice | `two_more`, `fourth_needed`, `Coordinate.fixed`, `contrast_suffices` |
| A and B probabilities and one-draw comparison | `Example.cell_counts`, `Example.one_draw` |
| General independent repetitions and weakening the early weights | `Testing.optimal`, `Testing.sandwich`, `Weak.resources`, `Weak.no_uniform_budget` |

The paper's A and B are `Example.Left` and `Example.Right`. C, D and S are `Coordinate.A`, `Coordinate.B` and `Coordinate.S`. Lean checks the mathematical definitions here. Agreement with a separate implementation, the strict improvement for every sample size from two onward, the integer crossings and the two sensitivity classifications require separate arguments. The order of growth in Theorem 5 follows by elementary algebra from the inequalities.

## Reading copy and integrity

[paper.tex](paper.tex) and [figures.py](figures.py) generate the PDF. The reference rendering uses pdfLaTeX from TeX Live 2023 and ReportLab 4.4.9 under Python. Run `python3 -IB render.py` in an environment with those tools. It builds in a new directory, checks the layout log and compares the byte stream. A different font or TeX installation can change the PDF. The numerical and Lean checks do not require TeX.

The [checksum list](SHA256SUMS) covers the 41 files in this study, including the paper. In this directory run `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`. The repository’s main page also gives the SHA-256 of the complete download.

## Citation

DeepRoots research project (2026). *When Pairs Reveal Groups but Hide Rates*. Working paper, v0.6, 21 December. [Paper and companion](https://github.com/Shagai/DeepRoots/tree/main/pairs-rates). For reproducible citations include the Git commit or the PDF checksum.
