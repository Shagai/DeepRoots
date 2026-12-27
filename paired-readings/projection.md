# Projecting the three tables onto the reference rate

This supplement to [pages 3–5 and 8](paper.pdf) explains [the exact membership test](checks/projection.py). It uses arbitrary within-pair timing and error associations, retaining the structural assumptions of the paper. In this calculation the error product mean may be zero. The [named inverse](checks/inverse.py) treats the nonzero case. The derivation below is a written argument.

## Input and output

A rate vector is $(x,r_2,r_3,t_2,t_3)$. A reading vector is $(u_1,u_2,p,q_1,q_2,\kappa)$ with $p$ the joint early probability. [direct.py](checks/direct.py) maps the vectors to exact tables indexed by tuples of signs in the orders $(R,F_2,F_3)$, $(R,F_2,Y_{21},Y_{22})$ and $(R,F_3,Y_{31},Y_{32})$. Use exact population fractions.

From the directory containing this guide, the following example reads and checks the first saved observation. It uses one feasible rational reference value to enclose the two limits of the unrestricted set.

```python
import json
from fractions import Fraction as Q
from pathlib import Path
from checks.inverse import read_panels, candidates
from checks.projection import attainable, bracket

example = json.loads(Path("checks/results.json").read_text())["four"][0]
tables = {
    panel: {tuple(1 if z == "+" else -1 for z in label): Q(v)
            for label, v in cells.items()}
    for panel, cells in example["panels"].items()
}
law = read_panels(tables)
print(sorted(c.physical(law)[0] for c in candidates(law, "either", "either")))
print(attainable(law, Q(4, 5)), attainable(law, Q(5, 6)))
print(bracket(law, Q(1, 3), bits=48))
```

The rates are $1/3,5/11,1/2,3/5$ under the disjunction. Without it $4/5$ is attainable but $5/6$ is not. The bracket encloses the open interval endpoints $0,\sqrt{2/3}$ with rational pairs. Page 8 supplies the proof that the endpoints are excluded. Each candidate can contain different quadratic radicals across sites. Use `compare_reference` for exact comparisons against rational values when the convenience method `physical` cannot return fractions.

Reading a law checks its labels, normalization, positivity, sign symmetry, overlaps and basic moment restrictions. It does not establish membership in the physical model. Use the feasibility calculations after reading it.

## Feasible retentions at one site

For a proposed $0<s<1-B$ put $\alpha=c_1/a_1$ and $\beta=c_2/a_2$. The observed summaries in the paper give

$$
 u_1=\frac{1}{1+\alpha s},\quad u_2=\frac{1}{1+\beta s},\quad
 q_j=c_j+a_j/s,\quad \kappa=T+V/s .
$$

After multiplication by $s$, all strict gain and error probability conditions are linear. There are three timing cases.

* When $T=V=0$, choose any coupling of the two timing flags and use $\kappa=0$.
* When $T=0$ and $V\ne0$, the flags must always disagree. This means $u_1+u_2=1$, or $\alpha\beta s^2=1$.
* Otherwise let $y=V/T$. Require $y\ge0$. Then $d=y/(s+y)$. The inequalities $d\ge |u_1-u_2|$, $d\le u_1+u_2$ and $d\le2-u_1-u_2$ give the three cuts below after multiplication by $(s+y)(1+\alpha s)(1+\beta s)$.

$$
\begin{aligned}
y+2y\min(\alpha,\beta)s+(y\alpha\beta-|\alpha-\beta|)s^2 &\ge0,\\
y+2s+(\alpha+\beta-y\alpha\beta)s^2 &\ge0,\\
-y+(\alpha+\beta+y\alpha\beta)s^2+2\alpha\beta s^3 &\ge0.
\end{aligned}
$$

After division by $s^2$ the first two left sides are nonincreasing. The last left side increases on the positive axis. Thus the remaining set is an interval, possibly empty or a singleton. The conditions are sufficient because a feasible timing pair and a feasible error pair can be drawn independently. Preserve closed endpoints at zero timing cells, and enforce the strict gain, error and physical conditions.

## Compatible sites

Transform the local intervals to $I_i$ for $w_i=1-B_i-s_i$ and denote their endpoints by $l_i,h_i$. For a proposed product $0<W<C$ trim each interval by the strict lower bound $w_i>(C-W)/(2B_j)$, $j\ne i$. The trimmed intervals must be nonempty and their product must contain $W$.

The product of two positive intervals covers the interval between the endpoint products, with an endpoint included only when both contributing endpoints are attained. Start with this original product interval. The extra requirements reduce to

$$
 W>C-2B_j h_i\quad(i\ne j),\qquad
 W>\frac{C l_i}{2B_i+l_i}\quad(i=2,3),\qquad
 W>(\sqrt{C+B_2B_3}-\sqrt{B_2B_3})^2.
$$

The first pair excludes empty trimmed intervals. For the lower product, expand the product of the two maxima of old and new lower endpoints. The mixed terms give the second pair. Multiplying the new thresholds gives $(C-W)^2<4B_2B_3 W$, equivalent to the last inequality for $W<C$. Any tie involving a new threshold is excluded. The upper ends are unchanged when the trims leave nonempty sets. Map this product interval through the decreasing function $x=(C-W)/(C+W)$.

## What the program decides

For rational $0<x<1$ set $W=C(1-x)/(1+x)$. Write $w_3=W/w_2$ and intersect the strict constraints in the single variable $w_2$. The strict cuts are linear after clearing positive denominators. The weak timing cuts each have constant sign or one crossing in that open interval, since each retention is monotone in $w_2$. This includes the two opposite cuts for a timing equality. Constant polynomials are handled without root finding.

The implementation compares each lower crossing with each upper one using a signed polynomial remainder sequence on the square-free lower polynomial. The sign query gives the sign of the upper test at the unique lower root. Zero allows a shared weak endpoint. A failed strict constraint always excludes a point. See [algebra.py](checks/algebra.py) and [the regression tests](checks/test_paired.py). The separate [quadratic arithmetic](checks/quad.py) supports the named inverse.

`attainable` tests one rational reference value. `bracket` needs a feasible rational witness and returns two rational enclosures. It cannot supply a witness for an irrational singleton, decide all endpoint inclusions by bisection or validate a sampling assumption.
