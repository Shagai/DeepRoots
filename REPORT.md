# Three histories, one distribution

**A limit on distinguishing inheritance from contact**

DeepRoots · Mathematical note 01 · Revised edition · 16 December 2026 · Lean 4.28.0

## 1. What the observations can tell us

If we knew the exact probability of every pattern across five positions, could we tell whether a feature was inherited or borrowed? In this example three different histories give the same answers.

> **Theorem for this example.** At the rates in Section 2, the histories have different distributions of earlier and later states together. Their final observations have the same distribution. From any finite number of independent repetitions of those final observations, the best success probability one rule can guarantee across all three histories is **one third**.

**What was known.** The one-third bound follows from [Steel and Székely (1999), Theorem 2](https://doi.org/10.1007/BF01609880). [Mitchell, Sumner and Holland (2018), Figure 3](https://doi.org/10.1093/sysbio/syy038) already exhibited three evolutionary scenarios with identical pattern probabilities in a different model.

**What we contribute.** We specify a five-position example, prove exactly why the copying times disappear from the final observations and check in Lean which earlier readings distinguish the histories. We claim no priority for the example or its formalization.

| History | Source group | How the source bit can spread |
| --- | --- | --- |
| H1 · Contact | Position 1 | Positions 2–5 can copy an earlier donor state. |
| H2 · Partial ancestry | Positions 1–2 | Positions 3–5 can copy that state. |
| H3 · Common ancestry | Positions 1–5 | All five can retain the ancestral state. |

All three allow the same final transfer. The source group specifies who can inherit the source bit.

### What is identifiable?

A history is identifiable if its observation law singles it out within the model. This is the criterion of [Rothenberg (1971), p. 578](https://doi.org/10.2307/1913267). Each final bit here is fair, yet positions 1 and 2 agree with probability 2/3. We can detect dependence while its cause remains ambiguous.

The positions are abstract. The bound compares only H1, H2 and H3 as specified here. We do not test H0, the wider alternative of independent evolution or convergence. The result gives no odds for Transeurasian and no verdict on the ancestry of any language family.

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

There are two distinct assumptions about contact here. The first round permits access to an earlier donor state even when the donor lineage has changed. The final transfer uses the updated state. If position 2 in H1 copied the current first bit instead, it would agree with that bit with probability `2/3 + (1/3)(1/2) = 5/6`. H2 would still give 2/3. This sensitivity calculation is separate from the Lean proof.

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

The equality holds for every input, so summing the input weights gives identical distributions. The coupling works at all common rates, including zero and one.

This is a special case of tracing copies back through successive maps, as in [Allen and McAvoy (2024), Eq. 3.1](https://arxiv.org/pdf/2207.02880#page=4). In our application, keep `D` in a separate slot. The early and late copying steps send disjoint sets of positions to that slot. Their combined effect depends only on the union. Only the composition rule is needed.

### An independent way to read the numbers

Fix `D = d`. Before the last transfer, site `i` has probability `(1 + rᵢ)/2` of matching `d` and `(1 − rᵢ)/2` of differing from it. Multiply these five probabilities and average over the two values of `d`. Call the result `A(y)` for the word `y`.

> `P(y) = (1 − t) A(y) + t I(y₁ = y₅) [A(y₁…y₄ 0) + A(y₁…y₄ 1)]`

The indicator `I` is one if the endpoints agree and zero otherwise. The two terms in brackets allow either previous fifth bit. The probability of `00000` is 15,553/76,800. For `00001` it is 429/25,600. Both results hold for each history. All 32 patterns have positive probability. A likelihood ratio comparing any two of these histories at these rates is always one.

![The 32 predicted probabilities have a common profile, peaking at 00000 and 11111.](figures/mass.svg)

**Figure 1.** All 32 final patterns in binary order, from 00000 to 11111. One common profile describes H1, H2 and H3. The dashed reference is 1/32 for independent fair bits. Total variation, half the sum of absolute probability differences from that reference, is 4,213/9,600.

**Lean checks.** [sameSeed](DeepRoots/Histories.lean) gives the coupling. [mass_formula](DeepRoots/Mass.lean) derives the probabilities from the experiment. [exact_mass](DeepRoots/Table.lean) proves all 32 entries. [fair_marginal and not_independent](DeepRoots/Dependence.lean) address independence directly.

## 4. What the one-third limit means

Fix the history and rates. Repeat independently any finite number of times, redrawing all twelve inputs each time. Real features can be dependent. Observing donor paths would change the experiment.

Write `P` for the common sample law. One rule uses only sample `x` and independent randomness. It names history `i` with probability `qᵢ(x)`. Abstention counts as a miss.

### The established bound

[Steel and Székely (1999), Theorem 2](https://doi.org/10.1007/BF01609880) bound mean success by the sum of pointwise upper bounds on the sample probabilities divided by the number of labels. Here `P` itself supplies those bounds and sums to one. Their decoder always answers. Assigning all abstentions to one label can only increase or preserve each success probability.

### Keeping track of abstention

Sum the three success probabilities under `P`. At each sample the three call probabilities add up to the probability of answering. Its average is coverage.

> `Mean success = E_P[q₁ + q₂ + q₃] / 3 = coverage / 3 ≤ 1/3.`

For an alternative derivation use [Franc, Prusa and Voracek (2023), Eqs. 1 and 5](https://jmlr.org/papers/volume24/21-0048/21-0048.pdf#page=4). With joint mass `P(x)/3` and unit loss for rejection or error, the average loss is `1 − coverage / 3`. Averaging over randomized guesses preserves the identity.

| Decision rule | H1 | H2 | H3 | Mean |
| --- | --- | --- | --- | --- |
| Always name H1 | 1 | 0 | 0 | 1/3 |
| Guess uniformly | 1/3 | 1/3 | 1/3 | 1/3 |
| Guess uniformly 60% of the time | 1/5 | 1/5 | 1/5 | 1/5 |

The last rule abstains 40% of the time. Its overall success rate is 20%.

### A sharp guarantee

Some history has success at most the mean. The bound rules out a uniform 80% guarantee. Uniform guessing attains one third under each. This worst-case conclusion needs no prior. With unequal priors, the best prior average is the largest prior weight. Always naming a most probable history attains it, by Steel and Székely’s Theorem 4.

[Chatzikokolakis et al. (2008), Proposition 7.4](https://www.chatzi.org/papers/jcs08.pdf#page=36) explicitly treat independent repetitions with identical channel rows. Three equally likely labels give error at least 2/3. Their decision functions are deterministic. Averaging preserves the inequality.

**Lean checks.** [Decision.lean](DeepRoots/Decision.lean) proves the coverage identity, the sharp bound, the failure of uniform 80% recovery and the prior ceiling. [experiment_eq](DeepRoots/Histories.lean) supplies the equality without assuming it.

## 5. What an earlier observation buys

Now record the earlier values at positions 2 and 3 as well as the five final bits. Compare each earlier value with the final bit at position 1. The model keeps a retained bit stable and makes a recipient's earlier local baseline independent of the source.

| History | Earlier 2 agrees with final 1 | Earlier 3 agrees with final 1 |
| --- | --- | --- |
| H1 | 1/2 | 1/2 |
| H2 | 2/3 | 1/2 |
| H3 | 2/3 | 13/20 |

These two probabilities distinguish the three **laws**. The two comparisons share a reference bit. In H3 the agreements are dependent because both become more likely when that reference matches the source. All three can produce the same all-zero observation with positive probability. No rule can be correct with certainty under all three histories from one sample. Some outcomes can still rule out an alternative. For instance, a change at position 2 between perfect snapshots excludes H2 and H3 under the stipulated stability assumption.

### Why these particular numbers?

Code the two bit values as opposite signs. For a group member the earlier sign has conditional mean `rᵢ` times the source sign. For a recipient it has conditional mean zero. The final sign at position 1 has conditional mean `r₁` times the source sign. Different positions use independent switches and baselines. The expected product is therefore `r₁rᵢ` for a member and zero for a recipient. Agreement is half of one plus this expected product.

### A wider partial-ancestry alternative

Suppose positions 1, 2 and 3 share the source and only positions 4 and 5 can borrow it. Even with perfect earlier observations at 2 and 3, this alternative and H3 have exactly the **same joint law of all seven observed bits**. The coupling leaves every recorded coordinate identical. An earlier reading at the omitted fourth position can distinguish their laws.

> The earlier bit at position 4 agrees with final 1 with probability **1/2** for the three-member group, versus **11/16** for H3.

The choice of which positions to observe matters. A set of measurements that resolves one list of candidate histories can leave a larger list ambiguous.

**Lean checks.** [Earlier.lean](DeepRoots/Earlier.lean) proves the agreement formulas, injectivity on the three selected histories, the remaining equality for the larger group and its difference at position 4.

## 6. When dates and readings are uncertain

For each of the two readings, choose the earlier value with probability `u` and the later one otherwise. Flip the recorded bit with probability `e`. All four flags are mutually independent and independent of the history inputs. Both readings use the same known `u` and `e` under all histories.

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

### An earlier Lean result

[Rémy Degenne and Lorenzo Luccioli’s Mathlib module (2025)](https://github.com/leanprover-community/mathlib4/blob/d5ebaafbfcd6327140b67d2668f3d22b9913366b/Mathlib/Probability/Decision/Risk/Basic.lean#L129-L132) already contains `bayesRisk_const`. When the distribution of the data is the same for every label, the optimal average loss equals that of the best fixed action in this finite problem. With three equal priors, each fixed guess has error 2/3. Abstention has error one.

[Our decision proof](DeepRoots/Decision.lean) uses finite sums directly. It does not invoke that lemma. The earlier theorem leaves two tasks here. We must derive the common law from the copying rules and analyze the additional readings.

This revision clarifies attribution and adds the comparison in Section 8. The [original Lean proof](https://github.com/Shagai/DeepRoots/tree/9a5b6b20c227c0a4faf6005a07add3a61d152669ace215ac4c5e7a02a19d7571) is unchanged. The mathematical checks and internal reviews were AI-assisted. No external peer review is claimed.

## 8. How close is the evolutionary precedent?

**Earlier result.** [Mitchell, Sumner and Holland (2018), Figure 3](https://arxiv.org/pdf/1709.04548#page=12) show that a tree with unequal rates and two histories with convergence can give the same probabilities for all eight binary patterns on three taxa. The two histories differ in which lineages converge. Their example uses different parameters from ours.

**Our comparison.** We apply earlier equations to the rates in Section 2 and add the same observation step to all three models. The following calculation is separate from the Lean theorem.

### Match the joint law of three signs

Represent 0 by −1 and 1 by +1, including the source `D`. Let `X` and `Y` be final positions 1 and 5. Conditioning on the final transfer, which copies `X` to `Y` with probability 1/4, gives

> `a = E[DX] = 1/2`,   `b = E[DY] = 29/40`,   `c = E[XY] = 11/20`.

Here `b = (3/4)(4/5) + (1/4)(1/2)` and `c = (3/4)(1/2)(4/5) + 1/4`. All three models below share the example’s symmetry under reversing every sign. Odd moments vanish. Expanding the indicator of a particular triple gives `P(d,x,y) = (1 + a dx + b dy + c xy)/8`. These three correlations determine the full triple law under this symmetry.

**One tree.** A fair central sign passes along three independent binary symmetric channels to `D, X, Y`. Choose positive edge correlations with squares `ab/c, ac/b, bc/a`, respectively `29/44, 11/29, 319/400`. The pairwise products of the positive roots give `a, b, c` by [Mitchell (2016), Eq. 4.36](https://arxiv.org/pdf/1606.07160v1#page=94).

**Two convergence histories.** In [Eq. 4.43](https://arxiv.org/pdf/1606.07160v1#page=96) write `p, m, q` for correlations of pairs 23, 13, 12. Taxa 2 and 3 are sisters. Taxa 1 and 2 converge. Use the orders `D,Y,X` and `X,Y,D`, giving `(p,m,q) = (c,a,b)` and `(b,a,c)`. For epoch lengths `s₁,s₂,s₃` write `u = exp(−2s₁)`, `v = exp(−2s₂)` and `z = exp(−s₃)`. Then

> `p = vz²`,   `m = uvz²`,   `q = 1 − z(1 − uv)`.

By [Eq. 4.45](https://arxiv.org/pdf/1606.07160v1#page=97) set `u = m/p` and `v = p/z²`. The positive root of `z² − (1−q)z − m = 0` lies between the square root of `p` and one. Indeed, `pq < m < min(p,q)` makes the polynomial negative at the former and positive at the latter. Thus all three factors lie strictly between zero and one.

### Recover the 32 final probabilities

In the earlier models `D` is a terminal coordinate. We add one step. Keep `X,Y` and use `D` to generate sites 2–4. Each site `i` independently matches `D` with probability `(1 + rᵢ)/2` using fresh randomness. Then hide `D`. In Section 2, given `D`, the middle sites are independent of one another and of the pair `(X,Y)`. The endpoints can remain dependent. The common step therefore matches every final word. It gives neither earlier snapshots nor a dated convergence history for five taxa.

## 9. References and scope

### Identification, decisions and formalization

T. J. Rothenberg (1971). [Identification in Parametric Models](https://doi.org/10.2307/1913267). Econometrica 39, 577–591. See the definitions on p. 578.

M. A. Steel and L. A. Székely (1999). [Inverting random functions](https://doi.org/10.1007/BF01609880). Annals of Combinatorics 3, 103–113. Theorems 2 and 4 in [Canterbury report 176](https://ir.canterbury.ac.nz/items/f35e1c7d-8629-4939-8871-a007d258107e), pp. 6–7.

M. A. Steel and L. A. Székely (2009). [Inverting Random Functions III: Discrete MLE Revisited](https://doi.org/10.1007/s00026-009-0023-z). Annals of Combinatorics 13, 365–382. The [proof of Theorem 2.3](https://arxiv.org/pdf/math/0608273#page=7) corrects the earlier Theorem 5. Section 4 does not use that theorem.

K. Chatzikokolakis, C. Palamidessi and P. Panangaden (2008). [On the Bayes risk in information-hiding protocols](https://doi.org/10.3233/JCS-2008-0333). Journal of Computer Security 16, 531–571. See Eq. 16 and Proposition 7.4.

V. Franc, D. Prusa and V. Voracek (2023). [Optimal Strategies for Reject Option Classifiers](https://jmlr.org/papers/v24/21-0048.html). Journal of Machine Learning Research 24(11), 1–49. Eqs. 1 and 5.

R. Degenne and L. Luccioli (2025). [Basic properties of the risk of an estimator](https://github.com/leanprover-community/mathlib4/blob/d5ebaafbfcd6327140b67d2668f3d22b9913366b/Mathlib/Probability/Decision/Risk/Basic.lean). Mathlib software, commit `d5ebaafb`. See `bayesRisk_const` and `bayesRisk_le_minimaxRisk`.

### Evolutionary models and interpretation

F. A. Matsen, E. Mossel and M. Steel (2008). [Mixed-up Trees: the Structure of Phylogenetic Mixtures](https://doi.org/10.1007/s11538-007-9293-y). Bulletin of Mathematical Biology 70, 1115–1139. Before the last copy we obtain their random cluster model (§2.1) on a star, retaining edge `i` with probability `rᵢ`.

J. E. Steif and J. Tykesson (2019). [Generalized Divide and Color Models](https://doi.org/10.30757/ALEA.v16-33). ALEA 16, 899–955. Compare the proof of Theorem 2.1(A). Group final positions by source input. Here even the partition before coloring agrees across histories.

B. Allen and A. McAvoy (2024). [The coalescent in finite populations with arbitrary, fixed structure](https://doi.org/10.1016/j.tpb.2024.06.004). Theoretical Population Biology 158, 150–169. See Eq. 3.1 for tracing sources.

J. Mitchell (2016). [Distinguishing Convergence on Phylogenetic Networks](https://arxiv.org/abs/1606.07160v1). PhD thesis, University of Tasmania. See Eqs. 4.36, 4.43, 4.45 and [Section 5.10](https://arxiv.org/pdf/1606.07160v1#page=128) on permutations.

J. D. Mitchell, J. G. Sumner and B. R. Holland (2018). [Distinguishing Between Convergent Evolution and Violation of the Molecular Clock for Three Taxa](https://doi.org/10.1093/sysbio/syy038). Systematic Biology 67, 905–915. See Figure 3 and the [three-taxon discussion](https://arxiv.org/pdf/1709.04548#page=5).

M. Hill, S. Roch and J. I. Rodriguez (2024). [Maximum Likelihood Estimation for Unrooted 3-Leaf Trees: An Analytic Solution for the CFN Model](https://doi.org/10.1007/s11538-024-01340-x). Bulletin of Mathematical Biology 86, 106. See Eqs. 12 and 16–18 for the tree calculation.

E. S. Allman, J. A. Rhodes and S. Sullivant (2012). [When Do Phylogenetic Mixture Models Mimic Other Phylogenetic Models?](https://doi.org/10.1093/sysbio/sys064) Systematic Biology 61, 1049–1059. [Theorem 1](https://arxiv.org/pdf/1202.2396v2#page=9) excludes some matches under other assumptions.

G. Jacques and J.-M. List (2019). [Save the trees: Why we need tree models in linguistic reconstruction (and when we should apply them)](https://doi.org/10.1075/jhl.17008.mat). Journal of Historical Linguistics 9, 128–167. Section 4.2.1 describes early loans sharing later sound changes. This linguistic parallel establishes no probability identity.
