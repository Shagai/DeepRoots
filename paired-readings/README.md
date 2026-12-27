# Which Independence Makes Two Readings Enough?

**DeepRoots mathematical working paper · 27 December 2026**

[Read the 17-page paper](paper.pdf) · [Main construction](proof/Transfer.lean) · [Stability theorem](proof/Stability.lean) · [Exact examples](checks/results.json) · [Projection guide](projection.md)

Two readings of the same site may independently select an early or a final state. They may instead make independent errors when recording their selections. If we know which pair is independent at each site, we can recover all five switching and copying probabilities in this model, assuming nonzero mean products of the error signs. Knowing that some independence holds can leave us with four answers.

| What we know in the example on pages 7–8 | Possible reference probabilities |
| --- | --- |
| Independent timing at both sites | 1/3 |
| One common rule, identity unknown | 1/3 and 3/5 |
| One rule per site, identities unknown | 1/3, 5/11, 1/2 and 3/5 |
| Neither guarantee required | Every value in the open interval $(0,\sqrt{2/3})$ |

Every row uses the same 40 observed probabilities. The early probability in the starting construction is 1/2. The first three rows impose at least one guarantee per site. For this law neither site can have both. The last keeps the same structural model, including independence of the timing pair from the error pair.

**The stronger statement.** Fix the final table. Choose any two strictly interior physical rate vectors that fit it. For any positive tolerance we can give one vector independent timing and the other independent errors at both sites, with exactly matching observations. Every timing and error cell can be within the tolerance, measured relative to the product of its own marginals. The local observations may change with the pair and the tolerance. Theorem 2 bounds the remaining ambiguity if at least one early probability per changed site has a known positive lower bound. The bound depends on the covariance of the two final signs conditional on the reference. This residual covariance can approach zero even when the ordinary covariance stays substantial.

The observations consist of a joint table of three final signs and two smaller local experiments, each observing the reference, one final sign and two readings of that site. There is no joint observation of the two sites’ readings. This differs from the earlier [five-sign experiment](https://github.com/Shagai/DeepRoots/tree/8714edd510b4870d2bc2d7adb8a6708d324efc2ba9df495b060a7e06c9d9016b/near-independence). A shared early source and two separate sources are indistinguishable here.

## Check the numbers

Run in the directory containing this guide, including after extracting the ZIP. The standard-library calculations require Python 3.11 or later. They use exact fractions, quadratic radicals and rational polynomial signs. No network, installation or random seed is needed for this part.

```sh
shasum -a 256 -c SHA256SUMS
python3 -IB check.py
python3 -IB check.py --early 1/100 --cells
```

On systems with GNU coreutils, `sha256sum -c SHA256SUMS` does the same file check. The manifest lists the files in this directory except itself.

The first Python command prints the four choices and checks two saved result files and 12 tests. The second also prints each labelled cell for a specified starting probability $0<e\le1/2$. The switch and copy vectors stay fixed when $e$ changes. The displayed local probabilities can change.

* [direct.py](checks/direct.py) enumerates the primitive signs and weighted switches for both outsider partitions. [calculate.py](checks/calculate.py) derives the same tables using even moments and verifies the controls. [stability.py](checks/stability.py) checks 20 further comparisons against the [stored tables](checks/stability.json).
* [inverse.py](checks/inverse.py) recovers exact candidates from population laws. Its inputs are three complete labelled tables. [projection.py](checks/projection.py) handles the case with no named restriction. The [guide](projection.md) describes the additional probability checks required after parsing.
* [test_paired.py](checks/test_paired.py) includes boundary and corruption tests. These numerical checks do not constitute a proof of the implementation or a sampling analysis.

## Check the proofs

Use Lean **4.28.0** and the nine dependency revisions in [lake-manifest.json](proof/lake-manifest.json), including mathlib at `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. For an existing cache, set `LEAN_PACKAGES` to the directory containing the dependency checkouts and their compiled libraries. Then run the verification driver.

```sh
python3 -IB proof/build.py --packages "$LEAN_PACKAGES"
```

The driver looks for the actual `lean` and `leanchecker` binaries in the usual Elan toolchain directory. Use `--bin /path/to/lean-4.28.0/bin` if they are elsewhere. It checks the pinned Git revisions and tracked source status, builds all ten local modules in a fresh temporary directory and audits eight type contracts, 44 named roots and 591 declarations. It finishes with `leanchecker --fresh -v Stability`. The only transitive axioms found were `propext`, `Classical.choice` and `Quot.sound`. This relies on the installed binaries, kernel and precompiled libraries. It does not verify the library build from source.

With a fresh installation, prepare the pinned dependencies first. From the `proof` directory build the default library and the additional imported tactic modules explicitly.

```sh
lake build Paired +Mathlib.Tactic.Linarith +Mathlib.Tactic.NormNum +Mathlib.Tactic.Positivity
```

This can download and build substantial dependencies. Keep the supplied manifest fixed. The **default Lake target is only Paired**. Return to this directory and run `python3 -IB proof/build.py --packages proof/.lake/packages` for the complete check. The ZIP contains the local sources and lockfiles. It excludes the Lean toolchain and compiled libraries.

| Result | Relevant files and declarations |
| --- | --- |
| Local inverse and full rates | [Paired](proof/Paired.lean) and [Branches](proof/Branches.lean), including `rates` |
| Conditional draws, both source partitions, 40 cells and their moments | [Panels](proof/Panels.lean), [Branches](proof/Branches.lean) and [Experiment](proof/Experiment.lean), including `all_cells` and `no_sharing_test` |
| Theorem 1 for any preselected compatible pair | [Extension](proof/Extension.lean) and [Transfer](proof/Transfer.lean), including `universal` |
| Four possible entries and a family attaining all four, each observed mass above 1/96 | [Four](proof/Four.lean) and [Experiment](proof/Experiment.lean), including `menu` and `saturated` |
| Lemma 1, the stronger local comparison and Theorem 2 | [Timing](proof/Timing.lean), [Diameter](proof/Diameter.lean) and [Stability](proof/Stability.lean), including `timing_control` and `stability` |
| Exact types and axiom dependency checks | [Check.lean](proof/Check.lean) and [build.py](proof/build.py) |

The formal matching construction uses small odds with gains between 1/4 and 5/16. The simpler written construction starts at gain 1/4. The existence theorem is common to both. The proof of the local comparison needs independent timing in the first explanation and a relative bound on the second timing table. The second error pair need not be independent in that lemma. The two-site theorem uses the disjunction. Some lemmas require only a subset of the probability assumptions. The model statements use the explicit tables in the linked files.

The unrestricted projection, decision risks, limiting coefficient, application advice and the correctness of the executable procedures are written or computational results outside the formal proof. Pages 15–17 distinguish earlier methods from this paper's deductions.

## Rebuild the paper

[Source](paper.tex) · [References](references.tex) · [Vector figures](figures.py) · [Renderer](render.py)

The reference rendering uses Python 3.12, ReportLab 4.4.9 and pdfLaTeX from TeX Live 2023 with the packages and fonts listed in the source. Run `python3 -IB render.py` to rebuild in a temporary directory, check layout warnings and compare the PDF byte for byte. Engine and font versions can change the bytes. Use `--preview new.pdf` for a separate copy. The numerical and Lean checks are independent of these tools.

## Status and citation

DeepRoots research project (2026). *Which Independence Makes Two Readings Enough? An exact ambiguity and a stability bound for three marginal tables*. Mathematical working paper. [Repository edition](https://github.com/Shagai/DeepRoots/tree/main/paired-readings). Cite the commit or the PDF checksum to identify an exact edition.

AI assistance was used in the research, exposition and checking. The paper has had internal review only. We make no priority claim. No linguistic data, inferred history or conclusion about a language family enters the calculation.
