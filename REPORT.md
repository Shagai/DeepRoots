# Three histories, one distribution

**A limit on distinguishing inheritance from contact**

DeepRoots · Mathematical note 01 · 16 December 2026 · Lean 4.28.0

## 1. What the observations can tell us

Imagine we knew the exact probability of every possible pattern across five positions. Could we then tell whether a shared feature was inherited or borrowed? In this experiment, three different histories make exactly the same predictions.

> **Theorem.** Three distinct histories have different distributions of earlier and later states together. Their final observations have exactly the same distribution. For any finite number of independent repetitions, the best success probability a single rule can guarantee across all three histories from the final observations is **one third**.

| History | Source group | How the source bit can spread |
| --- | --- | --- |
| H1 · Contact | Position 1 | Positions 2–5 can copy an earlier donor state. |
| H2 · Partial ancestry | Positions 1–2 | Positions 3–5 can copy that state. |
| H3 · Common ancestry | Positions 1–5 | All five can retain the ancestral state. |

All three include the same final transfer opportunity. The source group specifies which positions can inherit the bit. It does not constrain which values the others can happen to share.

### Why this matters

A history is **identifiable** within a model if its distribution of observations singles it out. More observations can help estimate that distribution. They cannot break an exact tie between distributions.

Each final bit is equally likely to be zero or one. Positions 1 and 2 agree with probability 2/3. Five independent coins of any biases cannot produce this joint distribution. Detecting dependence and identifying its cause are different tasks. Here the first succeeds and the second fails.

### Scope of the claim

These are stylized histories of a binary character. Positions are abstract and have no assigned language names. This example establishes overlap for selected mechanisms. It gives no odds for the Transeurasian hypothesis, no historical dates and no verdict on which families share an ancestor. The bound excludes H0, the broader alternative of independent evolution, convergence or shared tendencies. It does not compare averages over entire classes of histories.

**Lean entry point.** [identifiability_limit](DeepRoots.lean) joins the distinct histories, equality for every finite sample size, decision bound and attainability in one theorem.

## 2. A switch that acts at different times

Let `D` be a fair source bit and let each position `i` have its own fair baseline `Bᵢ`. Five switches `Cᵢ` turn on with probabilities `rᵢ`. A sixth switch `T` triggers the final transfer with probability `t`. All twelve inputs are mutually independent. The source bit belongs to the first lineage in H1, to the ancestral pair in H2 and to the ancestor of all five in H3.

| Position | 1 | 2 | 3 | 4 | 5 | Extra transfer |
| --- | --- | --- | --- | --- | --- | --- |
| Probability | 1/2 | 2/3 | 3/5 | 3/4 | 4/5 | 1/4 |

### The two transitions

**In the source group**, an active switch retains `D`. Otherwise the bit is replaced by its baseline. This happens before the earlier snapshot. The state then stays fixed until the last transfer.

**Outside the group**, the earlier state is the local baseline. In the next interval an active switch overwrites it with `D`. Otherwise the baseline remains. This is contact in the model.

Finally, if `T` is on, position 5 copies the **current value of position 1**. This can differ from the original source bit.

There are two distinct assumptions about contact here. The first round permits access to an earlier donor state even when the donor lineage has changed. The final transfer uses the updated state. Requiring every recipient to copy only a present-day donor would define a different model.

### One realization, following the same inputs

Take `D = 1`, five zero baselines, switches `01101` and an active final transfer. The three snapshots are five-bit words in position order.

| History | Earlier snapshot | Before final transfer | Observed word |
| --- | --- | --- | --- |
| H1 | 00000 | 01101 | 01100 |
| H2 | 01000 | 01101 | 01100 |
| H3 | 01101 | 01101 | 01100 |

Position 1 has already lost the source bit. The extra transfer therefore changes position 5 from one to zero. The three earlier snapshots differ. Their final words agree.

**Lean definitions.** [early, advance, finish and realize](DeepRoots/Histories.lean) specify both transitions. Lean uses indices 0 through 4 for positions 1 through 5.

## 3. Why the histories agree on every pattern

Use the same random inputs for the three histories. This is a coupling, a way to compare models on one probability space. At each position, the bit immediately before the final transfer is `D` when its switch is on and `Bᵢ` otherwise. This is true in both timing regimes. The last transfer then acts on identical words.

The equality holds for every input, so summing the input weights gives identical distributions. The coupling works for any common rates in the closed unit interval, including the example in Section 2.

### An independent way to read the numbers

Fix `D = d`. Before the last transfer, site `i` has probability `(1 + rᵢ)/2` of matching `d` and `(1 − rᵢ)/2` of differing from it. Multiply these five probabilities and average over the two values of `d`. Call the result `A(y)` for the word `y`.

> `P(y) = (1 − t) A(y) + t I(y₁ = y₅) [A(y₁…y₄ 0) + A(y₁…y₄ 1)]`

The indicator `I` is one if the endpoints agree and zero otherwise. The two terms in brackets allow either previous fifth bit. The probability of `00000` is 15,553/76,800. For `00001` it is 429/25,600. Both results hold for each history. All 32 patterns have positive probability. A likelihood ratio comparing any two of these histories at these rates is always one.

![The 32 predicted probabilities have a common profile, peaking at 00000 and 11111.](figures/mass.svg)

**Figure 1.** All 32 final patterns in binary order, from 00000 to 11111. One common profile describes H1, H2 and H3. The dashed reference is 1/32 for independent fair bits. Total variation, half the sum of absolute probability differences from that reference, is 4,213/9,600.

**Lean checks.** [sameSeed](DeepRoots/Histories.lean) gives the coupling. [mass_formula](DeepRoots/Mass.lean) derives the probabilities from the experiment. [exact_mass](DeepRoots/Table.lean) proves all 32 entries. [fair_marginal and not_independent](DeepRoots/Dependence.lean) address independence directly.

## 4. What the one-third limit means

Fix any finite number `n` of independent repetitions. Keep the history and its rates fixed and redraw all twelve inputs for each repetition. For each sample, the likelihood is the same product of probabilities under all three histories. Write `P` for this common sample law.

A decision rule may use the entire sample and its own randomness. For sample `x`, write `q₁(x)`, `q₂(x)` and `q₃(x)` for its probabilities of naming the three histories. The same rule is applied in every case. Their sum is at most one. The remainder is abstention, counted as a miss.

### The proof in one line

> `Mean success = E_P[q₁ + q₂ + q₃] / 3 = coverage / 3 ≤ 1/3.`

Here coverage is the probability of making any call. With equal prior weights, one third bounds the **average**. A rule that always names H1 is right every time under H1 and never right under H2 or H3. The table shows the chance of success under each history.

| Decision rule | H1 | H2 | H3 | Mean |
| --- | --- | --- | --- | --- |
| Always name H1 | 1 | 0 | 0 | 1/3 |
| Guess uniformly | 1/3 | 1/3 | 1/3 | 1/3 |
| Guess uniformly 60% of the time | 1/5 | 1/5 | 1/5 | 1/5 |

The last rule abstains 40% of the time. Its overall success rate is 20%.

### A sharp guarantee

Every rule succeeds at most one third of the time for some history. This rules out a uniform 80% guarantee. Guessing uniformly at random reaches one third for each history, so the bound is sharp. This worst-case conclusion needs no assumption about which historical explanation is most plausible.

With unequal prior weights, replace one third by the largest prior weight as the ceiling on prior-averaged success. Always choosing a most probable history attains that ceiling.

### Where the argument stops

Equality must cover everything the rule can use. Extra measurements, recorded donor paths or independently justified time constraints could change the experiment. The theorem uses independent repetitions. Real linguistic features can be dependent.

**Lean checks.** [Decision.lean](DeepRoots/Decision.lean) proves the coverage identity, the sharp bound, the failure of uniform 80% recovery and the prior ceiling. [experiment_eq](DeepRoots/Histories.lean) supplies the equality without assuming it.

## 5. What an earlier observation buys

Now record the earlier values at positions 2 and 3 as well as the five final bits. Compare each earlier value with the final bit at position 1. The model keeps a retained bit stable and makes a recipient's earlier local baseline independent of the source.

| History | Earlier 2 agrees with final 1 | Earlier 3 agrees with final 1 |
| --- | --- | --- |
| H1 | 1/2 | 1/2 |
| H2 | 2/3 | 1/2 |
| H3 | 2/3 | 13/20 |

These two probabilities distinguish the three **laws**. The two comparisons share a reference bit. In H3 the agreements are dependent because both become more likely when that reference matches the source. The all-zero input gives the same observation in all three cases and has positive probability, so no rule can guarantee success from one sample. Some outcomes can still rule out an alternative. For instance, a change at position 2 between perfect snapshots excludes H2 and H3 under the stipulated stability assumption.

### Why these particular numbers?

Code the two bit values as opposite signs. For a group member the earlier sign has conditional mean `rᵢ` times the source sign. For a recipient it has conditional mean zero. The final sign at position 1 has conditional mean `r₁` times the source sign. Different positions use independent switches and baselines. The expected product is therefore `r₁rᵢ` for a member and zero for a recipient. Agreement is half of one plus this expected product.

### A wider partial-ancestry alternative

Suppose positions 1, 2 and 3 share the source and only positions 4 and 5 can borrow it. Even with perfect earlier observations at 2 and 3, this alternative and H3 have exactly the **same joint law of all seven observed bits**. The coupling leaves every recorded coordinate identical. An earlier reading at the omitted fourth position can distinguish their laws.

> The earlier bit at position 4 agrees with final 1 with probability **1/2** for the three-member group, versus **11/16** for H3.

The choice of which positions to observe matters. A set of measurements that resolves one list of candidate histories can leave a larger list ambiguous.

**Lean checks.** [Earlier.lean](DeepRoots/Earlier.lean) proves the agreement formulas, injectivity on the three selected histories, the remaining equality for the larger group and its difference at position 4.

## 6. When dates and readings are uncertain

For each additional measurement, suppose the true earlier value is observed with probability `u`. Otherwise the later value is read. Independently flip the recorded bit with probability `e`. The two measurements have separate random flags and use the same fixed, known values of `u` and `e` under all histories.

If agreement probabilities at the two times are `a` and `b`, the measured agreement is

> `e + (1 − 2e) [u a + (1 − u) b].`

Subtracting recipient agreement from member agreement gives `u (1 − 2e) r₁rᵢ / 2`. At the benchmark rates, both differences are nonzero exactly when `u` is positive and `e` differs from one half.

![Smallest signature separation in percentage points. Every entry at zero timing quality or 50 percent error is zero.](figures/quality.svg)

**Figure 2.** For each pair of histories take the larger absolute difference between the two coordinates. The smallest of these three gaps is `3u |1 − 2e| / 20`. Values shown in percentage points, rounded to two decimals. Twelve of twenty illustrative settings separate the three examples. No historical rates were estimated.

### A statement about whole laws

If `u = 0`, the instrument never uses the earlier bit. If `e = 1/2`, a fair flip erases the input. In either case Lean proves equality of the entire measured laws by eliminating the earlier inputs. Equality of two summaries alone would be insufficient. A known error probability above one half reverses the association and still carries information.

**Unequal quality.** H1 at `u = 1/2, e = 0` and H3 at `u = 1, e = 1/4` give the same two agreements, `7/12` and `23/40`. Yet the reading at position 2 agrees with its own final bit with probability **5/6** versus **3/4**. The full laws differ. A first attestation alone cannot establish a pre-contact state.

**Lean checks.** [Reading.lean](DeepRoots/Reading.lean) proves both criteria for the three examples and the unequal-quality counterexample.

## 7. How to check the result

### Read the statement first

Open [DeepRoots.lean](DeepRoots.lean). The theorem `identifiability_limit` contains four claims. The complete histories are distinct. The recorded final samples have equal laws for every finite sample size. Every common decision rule has mean success at most one third. A rule exists attaining that value for each history.

Inspect the observation map and [probability definitions](DeepRoots/Finite.lean). The mathematical interpretation of a source group as inheritance and its complement as contact is a modeling choice. The proof checks the stated operations. It cannot establish that natural languages follow them.

### Rebuild and audit

Install [Lean with Elan](https://lean-lang.org/install/), Git and Python 3.11 or newer. From a fresh copy of the [repository](https://github.com/Shagai/DeepRoots), run

```sh
python3 -I scripts/verify.py --cache
```

This fetches the Mathlib cache for the modules used here. The toolchain and manifest pin Lean 4.28.0 and Mathlib v4.28.0. The [audit](Audit.lean) checks explicit theorem types and scans declarations from nine project modules. It admits only `propext`, `Classical.choice` and `Quot.sound`. The final replay uses [Lean's own kernel](https://github.com/leanprover/lean4/blob/v4.28.0/src/LeanChecker.lean) in a fresh environment. The kernel checks that each proof has the stated type. Replay uses the same kernel implementation. It adds a check of the compiled declarations, without providing an independent proof assistant.

A separate [Python calculation](scripts/verify.py) enumerates the 4,096 weighted input assignments per source group and compares the probabilities with the Lean table. It also checks the 20 settings and the unequal-quality example. Lean verifies the mathematical theorem directly. The numerical comparisons test the implementation. They do not formally verify the Python code.

To cite this result, identify the repository commit and the theorem name together. The timing and error assumptions in Section 6 apply only to the additional readings.

### Context and attribution

Thomas J. Rothenberg (1971) defines observational equivalence through the distribution of available observations in [Identification in Parametric Models](https://doi.org/10.2307/1913267), Econometrica 39(3), 577–591.

Elizabeth S. Allman, John A. Rhodes and Seth Sullivant (2012) study overlap in a different family of phylogenetic models. See [When do phylogenetic mixture models mimic other phylogenetic models?](https://doi.org/10.1093/sysbio/sys064) in Systematic Biology 61(6), 1049–1059.

The construction and formalization are presented as a DeepRoots example. No claim of priority or external peer review is made. The mathematical checks and internal reviews were AI-assisted.
