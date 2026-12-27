# DeepRoots

What can observations tell us about the history that produced them? These four mathematical studies use small probability models to examine how much we can learn, even with an ideal decision rule. None of these studies tests a language family.

## Which Independence Makes Two Readings Enough?

**Working paper · 27 December 2026**

[Read the paper](paired-readings/paper.pdf) · [Proof and reproducibility guide](paired-readings/README.md) · [Download the companion ZIP](https://raw.githubusercontent.com/Shagai/DeepRoots/main/downloads/paired-readings-2026-12.zip)

What if we have two readings of the same site? One guarantee concerns the stage selected by each reading. Another concerns the mistakes made when recording that stage. With the relevant guarantee named at each site and nonzero error product means, the model identifies five rates. If the guarantee stays unnamed, **the same 40 probabilities can fit reference rates of 1/3, 5/11, 1/2 and 3/5**.

[Theorem 1](paired-readings/proof/Transfer.lean) lets us start with any two rate vectors that fit the final observations. We can choose readings that make the two explanations agree exactly, even with every timing and error cell arbitrarily close to its own independent probability in relative terms. The local tables can vary with the pair and tolerance. [Theorem 2](paired-readings/proof/Stability.lean) bounds the ambiguity when early readings have a guaranteed chance of occurring and the final observations retain enough information.

Run `python3 -IB paired-readings/check.py` for the exact example. This AI-assisted study has had internal checks only. Pages 15–17 explain the connection to established methods and what the Lean proof covers. We make no priority claim.

**Companion ZIP SHA-256**

`71694df4712514138eb1dd9534e5ab7c23bbb2e27e7cabd1b60bebf844a5ff70`

## Nearly Independent Errors, Exactly Equal Laws

**Working paper · December 2026 · v0.7**

[Read the paper](near-independence/paper.pdf) · [Proof and reproducibility guide](near-independence/README.md) · [Download the companion ZIP](https://raw.githubusercontent.com/Shagai/DeepRoots/main/downloads/near-independence-v0.7.zip)

Two sites share a possible early source and can copy the same reference. Each reports a noisy reading taken early or late. If the reading errors are independent, the full distribution identifies the reference switching probability in this model. Allow even a little dependence and **1/7 and 1/3 can give exactly the same 32 probabilities**.

The [Lean proof](near-independence/proof/Near/Theorem.lean) constructs matching explanations at every prescribed departure from independence in a small interval, on either side. One early reading becomes rare. The common distribution may change with the departure. The paper also shows what information can recover the parameters. For a first check run `python3 -IB near-independence/check.py --cells` with Python 3.11 or later.

This AI-assisted study has had internal checks only. Priority remains open. Pages 13–14 and 19 explain the relation to earlier work, the limits of verification and the sources.

**Companion ZIP SHA-256**

`d67dd43d973dc6ea97e4980a6243b0a744075867408107ed9f14c830a258dc25`

## When Pairs Reveal Groups but Hide Rates

**Working paper · 21 December 2026 · v0.6**

[Read the paper](pairs-rates/paper.pdf) · [Proof and reproducibility guide](pairs-rates/README.md) · [Download the companion ZIP](https://raw.githubusercontent.com/Shagai/DeepRoots/main/downloads/pairs-rates-v0.6.zip)

In a three-site experiment, knowing the ten pair distributions tells us which sites share a source. One more measurement, a difference of two fourth moments, recovers the full distribution. Even then, an interval of transmission rates can fit it exactly.

How many observations does it take when the rates *are* identifiable? For two specified laws with equal prior probabilities, the best possible decision reaches 5% average error after **5,918,376 independent observations** of all five signs. Observing a single prescribed subset of at most three signs on each draw leaves the error at 50%, no matter how many draws we collect.

Lean checks the [classification](pairs-rates/Three/Identification.lean) and the [absence of a uniform finite sample bound](pairs-rates/Three/Detectability.lean). The [numerical thresholds](pairs-rates/endpoints.py) use separate interval calculations. To check them with Python 3.11 or later, run `python3 -IB pairs-rates/check.py` from the repository root.

This AI-assisted working paper has had internal checks only. It makes no priority claim. Pages 17–20 discuss earlier work, the scope of verification and the references.

**Companion ZIP SHA-256**

`5bc481dbb1554fd95874cdddee4381376267b726fa3f1fc582a15796738944f3`

## Three histories, one distribution

**How much can final observations tell us about the history that produced them?** This repository contains a Lean 4 proof and a nine-page mathematical note on inheritance, contact and identifiability.

[Read the report](REPORT.md) · [PDF with figures](report.pdf) · [Main theorem](DeepRoots.lean) · [Check the proof](#check-the-proof)

**What is established?** The statistical bound follows from [Steel and Székely (1999), Theorem 2](https://doi.org/10.1007/BF01609880). [Mitchell, Sumner and Holland (2018), Figure 3](https://doi.org/10.1093/sysbio/syy038) give a three-way evolutionary example in a different model. [Mathlib](https://github.com/leanprover-community/mathlib4/blob/d5ebaafbfcd6327140b67d2668f3d22b9913366b/Mathlib/Probability/Decision/Risk/Basic.lean#L129-L132) already contains a general theorem on optimal risk for identical observation laws.

**What DeepRoots adds.** We give a worked five-position construction and a Lean proof of its observable equivalence, decision bounds and sensitivity to earlier readings. The revised note gives a separate algebraic comparison in Section 8 and the sources in Section 9. The [original proof](https://github.com/Shagai/DeepRoots/tree/9a5b6b20c227c0a4faf6005a07add3a61d152669ace215ac4c5e7a02a19d7571) is unchanged. We claim no priority for this particular example.

## The result

Three concrete models of a binary feature give different earlier histories. One uses a donor, one gives two positions a shared source, and one gives all five a shared source. All allow a final transfer. They agree **exactly** on the probabilities of all 32 possible final patterns. That equality survives every finite number of independent repetitions.

A decision rule sees the final sample and may randomize or abstain. At least one of the three histories has success probability **at most 1/3**. Guessing uniformly attains 1/3 under each. With equal prior weights the average success is exactly the probability of making a call divided by three. With other prior weights, the best possible prior-averaged success equals the largest prior weight.

![One probability profile for each of the three histories. Both constant patterns have probability just over 20 percent.](figures/mass.svg)

The bits are individually fair and jointly dependent. The cause of that dependence is ambiguous here. The construction proves overlap for the specified models. It gives no empirical verdict on the Transeurasian hypothesis or any language family.

## Read the Lean theorem

[`DeepRoots.identifiability_limit`](DeepRoots.lean) has four parts. Read `∀` as “for every”, `∃` as “there exists” and `∧` as “and”.

| Statement | Meaning |
| --- | --- |
| `Function.Injective … history` | The three distributions of the two snapshots together really differ at the benchmark rates. |
| `∀ n … experiment … = experiment …` | Once only the final observations remain, each history gives the same law at every finite sample size. |
| `∀ n … r.mean … ≤ 1/3` | Every common randomized rule satisfies the equal-weight ceiling. Abstaining counts as a miss. |
| `∀ n, ∃ r, ∀ h … = 1/3` | One rule attains the ceiling under every history. |

The proof derives observation equality from the transitions. Each possible set of inputs produces the same final word across histories. This argument works for any common switch probabilities. The strict differences between complete histories and the numerical claims use the stated benchmark rates.

### Which information could break the tie?

Earlier values at positions 2 and 3 separate the three selected distributions under explicit timing and stability assumptions. With the same known measurement quality in all three models, the measured laws are distinct exactly when the chance of reading the earlier state is positive and the error rate differs from 1/2.

The result changes if the list of alternatives grows. A source group of positions 1, 2 and 3 produces the **same distribution of all seven observed bits** as a source group of all five. An earlier observation at position 4 separates those two examples. Sections 5–6 of the [note](REPORT.md) also explain why a tie between two summaries can coexist with different full distributions.

## Check the proof

Install [Elan and Lean](https://lean-lang.org/install/), Git and Python 3.11 or later. The verifier uses the Python standard library. Start with a clean checkout.

```sh
git clone https://github.com/Shagai/DeepRoots.git
cd DeepRoots
git rev-parse HEAD
python3 -I scripts/verify.py --cache
```

The first run needs network access for the official Lean 4.28.0 toolchain, the [pinned packages](lake-manifest.json) and the Mathlib cache for the direct imports and their dependencies. Once those are available, run `python3 -I scripts/verify.py`. The default includes an additional kernel replay. The `--quick` option skips only that last step. Set `LEAN_NUM_THREADS=2` to limit parallel work.

1. Lake builds the nine project modules. The [verifier](scripts/verify.py) checks the Lean version and commit, all nine dependency revisions and tracked dependency changes.
2. [Audit.lean](Audit.lean) checks definitions, theorem statements and transitive axiom dependencies. At this revision it scans 365 declarations, including generated helpers. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. A project axiom, unsafe or partial declaration, or proof depending on a placeholder fails the audit.
3. [Export.lean](scripts/Export.lean) prints the 32 proved integer numerators. Python independently enumerates 4,096 weighted inputs for each of four source groups, compares the masses, checks 120 labeled agreement probabilities across 20 measurement settings and tests the extra examples. These are exact arithmetic tests. Lean does not verify the Python implementation.
4. `lake env leanchecker --fresh -v DeepRoots` replays the project and its imports in a fresh environment using [Lean’s kernel](https://github.com/leanprover/lean4/blob/v4.28.0/src/LeanChecker.lean). This check shares an implementation with the original kernel.

Success ends with `Full checks passed, including fresh kernel replay.` The checks establish mathematical statements about this model. The correspondence with a real historical process requires separate evidence.

### Source map

| File | Role |
| --- | --- |
| [Finite](DeepRoots/Finite.lean) | Normalized real-valued masses, expectations and independent products |
| [Histories](DeepRoots/Histories.lean) | Two snapshots, coupling, equality for every sample size and nonidentifiability |
| [Decision](DeepRoots/Decision.lean) | Coverage, average and worst-case guarantees, unequal priors and attainability |
| [Mass](DeepRoots/Mass.lean) and [Table](DeepRoots/Table.lean) | Probability formula, all 32 values with denominator 153,600, positivity and distance to uniform |
| [Earlier](DeepRoots/Earlier.lean) and [Dependence](DeepRoots/Dependence.lean) | Distinct histories, a surviving ambiguity, fair marginal laws and failure of independence |
| [Reading](DeepRoots/Reading.lean) | Timing uncertainty, reading errors, equivalence criterion and unequal calibration |

### Rebuild the figures and PDF

Typesetting is optional. [The renderer](scripts/render_report.py) reads [REPORT.md](REPORT.md) and the integer table. It computes Figure 2 from the minimum of the two absolute agreement gaps. The release rendering used CPython 3.12.16, the [pinned rendering packages](requirements-report.txt) and zlib 1.2.12. A separate installation with CPython 3.12.13 on the same host produced identical bytes.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements-report.txt
.venv/bin/python -I scripts/render_report.py --check
```

Omit `--check` to regenerate the PDF and SVG files. The byte comparison is sensitive to library and compression versions. It is separate from proof verification.

### Citation

DeepRoots (2026). *Three histories, one distribution. A limit on distinguishing inheritance from contact.* Mathematical note 01, revised edition, 16 December. Cite the commit you checked and the theorem `DeepRoots.identifiability_limit`. This is an AI-assisted mathematical example with internal checks. It has no claim of priority or external peer review.
