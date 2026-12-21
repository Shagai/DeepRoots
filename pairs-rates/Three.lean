import Three.Contrast
import Three.Detectability

/-!
# When pairs reveal groups but hide rates

`Three.identification` is the pointwise classification for the primitive
experiment. `Three.alternatives` covers every failure point and `Three.groups`
recovers the grouping from marginals through order two. `Three.two_more` and
`Three.fourth_needed` establish sufficiency and sharpness in order. The
numerical interface `Three.Example.cell_counts` checks both 32-cell tables. `Three.Coordinate.fixed` shows that one predetermined fourth
coordinate product cannot suffice throughout the experiment.
`Three.contrast_suffices` proves that their difference suffices with the pairs.
`Three.Weak.resources` bounds finite-sample requirements in a family
with two attenuated early contributions. Exact integer sample thresholds
are computed separately, outside Lean.
-/
