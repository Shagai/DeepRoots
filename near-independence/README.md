# Nearly Independent Errors, Exactly Equal Laws

[Read the 19-page paper](paper.pdf) · [Real-valued theorem](proof/Near/Theorem.lean) · [Exact example](Collision.lean) · [Checksums](SHA256SUMS)

**DeepRoots research project · Working paper v0.7 · December 2026**

Two sites share a possible early source and can copy the same reference. Each reports a noisy sign, taken either early or late. We observe the three final signs and the two readings together. Even if we know the probability of **each of the 32 labelled outcomes**, can we tell how often the reference switched on?

With independent reading errors the answer is yes, under the assumptions on page 2. With an arbitrarily small allowance for dependence the answer can be no. The reference probabilities **1/7 and 1/3** can fit exactly the same observations. This ambiguity costs at least **2/21** in worst-case expected absolute error on the pair for any number of independent draws. The midpoint attains that bound.

## What varies, and what stays fixed

For error signs with positive means, define the multiplier as their mean product divided by the product of their means. Independence gives multiplier 1. For each prescribed departure $0<\eta\le 4753/295570$ there is a pair with multipliers $(1,1-\eta)$ and there is a pair with $(1+\eta,1)$. The two switch triples stay fixed. Both copying probabilities differ between the two explanations. All four error masses exceed 1/12 and all observed masses exceed 1/50000.

The common distribution **can change** with the departure and its sign. One early reading becomes rare. The two sites need not have the same marginal error rates across explanations. Page 11 quantifies how lower bounds on both early probabilities can limit ambiguity. Pages 15–18 give an inverse with at most three solutions for a nonzero multiplier, generic uniqueness and sufficient calibrations. Whether three admissible solutions can occur remains open here.

This AI-assisted mathematical study has had internal checks only. Page 13 compares earlier constructions and page 19 gives sources. We make no priority claim. No language data or fitted histories enter the argument. The conclusion concerns the specified measurement model.

## Reproduce the calculations

Run the commands in the extracted `near-independence` directory. Use Python 3.11 or later with the standard library. No installation, network or random seed is needed for these checks. Start by verifying the files with `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS`.

```sh
python3 -IB check.py --cells
python3 -IB test_exact.py
python3 -IB family.py
python3 -IB family.py --p 7/706 --bounds
python3 -IB inverse.py
```

* [check.py](check.py) compares complete integer counts with a separate calculation by conditioning, checks positivity and equality, and regenerates the statements in [Counts.lean](Counts.lean) in memory. The raw signs at site 2 use the opposite reading orientation to page 9. Flipping that reading in both models permutes cells and preserves the multiplier.
* [family.py](family.py) matches the rational example to the continuous construction and encloses a scalar root by 96 rational bisections at each requested scale. Use `--bounds` to see exact endpoints. The default table shows five rounded values. Exact observational equality holds at the roots.
* [test_exact.py](test_exact.py) includes a check on the nonzero-moment assumption. Set the error multiplier to zero at the parameter point on page 18. One rival keeps both the gain and timing at site 2. Another keeps its copy probability. Each changes the reference probability from 1/2 to 3/5 and preserves all 32 cells. These cases fall outside Theorem 2.
* [inverse.py](inverse.py) checks the modulo-seven certificate and solves the example using exact fractions. Three algebraic roots give **two admissible explanations**. The third has vanishing active weight and fails the strict model. The code checks both surviving vectors against all 32 probabilities.

## Two Lean checks

Use the Lean 4.28.0 release with `leanchecker` (commit `7e01a1bf5c70fc6167d49c345d3bf80596e9a79b`). The first command needs only that installation. The second also needs Git and a prepared dependency directory.

```sh
python3 -IB check.py --lean
python3 -IB proof/build.py --packages /path/to/the/built/.lake/packages
```

**Finite example.** The first command compiles [Collision.lean](Collision.lean) and [Counts.lean](Counts.lean) in a new directory. It checks six named results with no axioms and runs `leanchecker --fresh` on both modules. It needs no mathlib.

**Real parameters.** For an existing cache, point `--packages` at the directory containing `mathlib` and its siblings. For a fresh installation, run `lake build` from `proof/` with the supplied [manifest](proof/lake-manifest.json) and toolchain, then return here and run `python3 -IB proof/build.py`. This preparation can download and build substantial dependencies. Keep the manifest fixed. The expected mathlib revision is `8f9d9cff6bd728b17a24e163c9402775d9e6a365`.

The [checker](proof/build.py) verifies the dependency revisions and tracked files, then recompiles 14 local modules in a new directory. The [audit](proof/Audit.lean) checks 19 named results and the transitive axioms of 364 declarations. The expected axioms are `propext`, `Classical.choice` and `Quot.sound`. A separate `leanchecker --fresh -v Near` pass replays the project. The toolchain and compiled dependencies are trusted. The checker does not rebuild mathlib.

| Where to look | What is checked |
| --- | --- |
| [Model](proof/Near/Model.lean) and [sampling](proof/Near/Sampling.lean) | Admissible parameters, primitive draw probabilities and their expansion |
| [Scalar root](proof/Near/Root.lean), [uniqueness](proof/Near/Monotone.lean) and [prescription](proof/Near/Prescribed.lean) | A continuous choice of root that attains each claimed departure |
| [Theorem](proof/Near/Theorem.lean) | `Near.Agreement`, `Near.below`, `Near.above` and `Near.near_independence`, including exact equality of the full labelled laws |
| [Calibration](proof/Near/Calibrated.lean) | `Near.calibrated` recovers all parameters when the multiplier is known in the formal subfamily |

The real development uses gains in $[1/6,1/3]$ and multipliers in $(0,2]$. This suffices for the existence result. The wider inverse, genericity, stability and decision bounds have written proofs. Lean checks the mathematical definitions. The Python implementations and the mapping between the two Lean developments have separate checks.

## Rebuild the paper

[paper.tex](paper.tex), [inverse.tex](inverse.tex), [references.tex](references.tex) and [figures.py](figures.py) are included. The reference rendering used Python 3.12, ReportLab 4.4.9 and pdfLaTeX from TeX Live 2023 with the fonts specified in the source. Run `python3 -IB render.py` to rebuild in a temporary directory, check the layout log and compare the PDF byte for byte. Tool and font versions can affect the result. Use `--preview new.pdf` for a separate reading copy. The mathematics checks do not require these rendering tools.

## Citation

DeepRoots research project (2026). *Nearly Independent Errors, Exactly Equal Laws*. Working paper v0.7. [Paper and companion](https://github.com/Shagai/DeepRoots/tree/main/near-independence). Include the commit or the PDF checksum for an exact version.
