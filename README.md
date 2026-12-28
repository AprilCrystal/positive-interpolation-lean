# Positive Hermite interpolation in Lean 4

[![Lean](https://github.com/AprilCrystal/positive-interpolation-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/AprilCrystal/positive-interpolation-lean/actions)

A proof of **Theorem 6.4** of OpenAI, [*Artin holomorphy and positive interpolation*](https://github.com/openai/math/tree/main/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026), December 25, 2026 edition, Section 6, pp. 22–28. The input consists of the frequency counts (6.1), the support condition (6.2) and a smooth real family of decay $`a`$. The construction includes the infinite product, the choice of contours and every interpolation step.

**中文证明**　[定理 6.4 与定量界](docs/theorem64.zh.md) · [正函数构造](docs/proof.zh.md) · [配对乘积与有限差分选高](docs/product.zh.md) · [分簇插值与截断](docs/clusters.zh.md)

## Main result

Give each real frequency $`\gamma`$ an integer multiplicity $`m_\gamma=m_{-\gamma}\ge0`$, zero off the node set. In each interval $`[u,u+1]`$ require the total multiplicity to be at most $`D\log(2+|u|)`$. A closed set $`E`$ has room at $`T`$ if, for each $`L\ge1`$, it contains an interval of length $`L`$ centered within $`CL`$ of $`T`$, where $`C\ge1`$.

For $`0 < a < B`$ there is a **single nonnegative smooth** $`P`$ of decay $`B`$, supported on $`E`$ at every label $`h`$. With $`\widehat f(z,h)=\int_{\mathbb R} e^{zx}f(x,h)\,dx`$, for each $`j < m_\gamma`$ we have

```math
\partial_z^j(\widehat P-\widehat f)(i\gamma,h)
=\begin{cases}0 & \gamma\ne0,\\ c_j & \gamma=0.\end{cases}
```

Each $`c_j`$ is real and independent of $`h`$. For **every** $`j\ge0`$ the same interpolant satisfies

```math
\|P(T+\cdot,\cdot)\|_{B,j}
\le C_j\exp\left(\frac{(1+(a+B)C)H}{\delta}\right)
e^{a|T|}\|f\|_{a,j+k}.
```

The weighted seminorm takes the supremum of $`e^{a|x|}|\partial_x^i f(x,h)|`$ over all $`i\le j`$, points and labels. Here $`\delta>0`$ is any lower bound for the absolute values of the nonzero frequencies. Distinct nonzero frequencies can be arbitrarily close. The constants are defined in [Iteration](PositiveInterpolation/Iteration.lean) and [Passage](PositiveInterpolation/Passage.lean).

```math
\begin{aligned}
 b &= B+4+8aC, & H &= b\pi D\log 2,\\
 k &= \lceil M+2+(a+B)C(M+3)\rceil .
\end{aligned}
```

The contour degree $`M`$ and the loss $`k`$ depend only on $`a,B,C,D`$. The prefactor $`C_j`$ also depends on $`j`$. Lean allows any label type with uniform bounds, including the finite nonempty case of the paper.

## How to use the theorem

```lean
import PositiveInterpolation

open PositiveInterpolation

#check theorem64_of_intervals
#check theorem64
#check Window.Example.lattice_half_line
```

[Theorem64](PositiveInterpolation/Theorem64.lean) has two entry points. `theorem64_of_intervals` derives a gap from (6.1), stated for each finite subset of a unit interval. `theorem64` uses a supplied gap through [Nodes](PositiveInterpolation/Nodes.lean). [Counting](PositiveInterpolation/Counting.lean) proves local finiteness and countability and supplies `Nodes.of_unit_intervals`. Neither entry point asks for any contour data. The proofs use classical choice and are noncomputable.

## Proof guide

All names below are relative to `PositiveInterpolation`. The first four rows give the inputs to the support step.

| Paper | Lean entry point | Key idea |
|---|---|---|
| Lemma 6.7 | [positive_majorant](PositiveInterpolation/Majorant.lean) | Normalized symmetric shifts and one smoothing |
| Formula (6.5) | [Window.Paired.formula65](PositiveInterpolation/Divisor.lean) | Paired factors, locally uniform convergence, exact multiplicities |
| Lemma 6.8 | [Window.lemma68](PositiveInterpolation/Rectangles.lean) | A finite grid controls the product of nearby distances |
| Lemma 6.10 | [Window.lemma610](PositiveInterpolation/Seminorm.lean) | A Gaussian factor and one rectangle per cluster |
| Lemma 6.11 | [Window.lemma611](PositiveInterpolation/Seminorm.lean) | A common inverse-square bound for the two series |
| Theorem 6.4 | [theorem64](PositiveInterpolation/Theorem64.lean) | Geometric bounds at every order, summation and translation |
| Remark 6.12 | [Window.Example.two_sided64](PositiveInterpolation/Sharpness.lean) | Upper and lower exponential bounds on the same two-node family |

### A deterministic majorant

Start with $`s(x)=1/\cosh(bx)`$. For each positive frequency repeat the following operation according to its multiplicity, taking $`h=\pi/(2\gamma)`$.

```math
T_h f(x)=\cosh(bh)\frac{f(x+h)+f(x-h)}2.
```

The [normalization](PositiveInterpolation/Kernel.lean) gives $`s\le T_hs\le\cosh^2(bh)s`$. The logarithmic cost is at most $`\min(2b|h|,b^2h^2)`$. The [counting estimate](PositiveInterpolation/Density.lean) uses the linear bound at low frequencies and the quadratic one at high frequencies. The increasing [limit](PositiveInterpolation/Limit.lean) is [smoothed once](PositiveInterpolation/Smooth.lean). Each step contributes a factor $`\cosh(bh)\cosh(zh)`$ to the [transform](PositiveInterpolation/Laplace.lean), giving the required [zero orders](PositiveInterpolation/Zeros.lean).

### From nodes to contours

[Pair](PositiveInterpolation/Pair.lean) groups opposite frequencies, counting zero just once. This gives quadratic decay of the error from one. [Mass](PositiveInterpolation/Mass.lean) controls its sum, and [Product](PositiveInterpolation/Product.lean) proves local uniform convergence on a wider strip.

For $`N`$ nodes in a cell counted with repetition, [Grid](PositiveInterpolation/Grid.lean) takes the $`N`$th finite difference of a monic polynomial. Among $`N+1`$ equally spaced candidates, one has distance product at least $`(8e)^{-N}`$. [Cuts](PositiveInterpolation/Cuts.lean) and [EdgeProduct](PositiveInterpolation/EdgeProduct.lean) give the bound $`1\le r_n^M|U|`$ on every edge, with $`r_n=2+|n|`$. The same heights work for all $`0 < a < b`$. [Window.standardStrip](PositiveInterpolation/Rectangles.lean) supplies the resulting data to Lemmas 6.10 and 6.11.

### From one step to the full theorem

[CauchyBox](PositiveInterpolation/CauchyBox.lean) proves both rectangular Cauchy formulas. [Levels](PositiveInterpolation/Levels.lean) assigns each node to a unique rectangle. [Cluster](PositiveInterpolation/Cluster.lean), [ShiftLine](PositiveInterpolation/ShiftLine.lean) and [Invert](PositiveInterpolation/Invert.lean) give the transform, spatial bounds and Fourier inversion. [Scales](PositiveInterpolation/Scales.lean) reduces the logarithmic window coefficient from $`M+5`$ to $`M+3`$ for a fixed contour degree.

At each support step only the retained part pays $`k`$ derivatives. The remainder gains one order until it reaches order zero. [Contraction](PositiveInterpolation/Contraction.lean) uses this to prove $`\|f_\ell\|_{a,j}\le2^{-\ell}L_j\|f_0\|_{a,j}`$ by induction on $`j`$. [SmoothSum](PositiveInterpolation/SmoothSum.lean) and [Passage](PositiveInterpolation/Passage.lean) pass all derivatives and transform data through the sum. [Translation](PositiveInterpolation/Translation.lean) puts the output back at the requested center and computes the common real correction by the binomial formula.

## Examples and scope

* [Example](PositiveInterpolation/Example.lean) tests the individual cluster and support steps on a triple zero.
* [Lattice](PositiveInterpolation/Lattice.lean) prescribes the same positive multiplicity at every integer and places the result on a shifted half-line.
* [Sparse](PositiveInterpolation/Sparse.lean) treats pairs at distances tending to zero with support in $`\bigcup_{n\ge0}[4^n,2\cdot4^n]`$. Both the absence of a positive separation and the unbounded support gaps are proved.
* [Sharpness](PositiveInterpolation/Sharpness.lean) fixes a negative smooth bump and the two simple nodes $`\pm\delta`$. Every nonnegative interpolant for this input satisfies $`\|P\|_{B,0}\ge(B/2)e^{B\pi/(2\delta)}`$ for $`0 < \delta\le1`$. This proves the need for exponential growth. The optimal coefficient in the exponent remains open in the cited text.

The scope is the analytic interpolation theorem and its estimates. The number-theoretic applications elsewhere in the paper are outside this project.

## Verify

Install [elan](https://github.com/leanprover/elan), then run from the repository root.

~~~sh
lake exe cache get
bash scripts/audit.sh
~~~

Lean and mathlib are pinned to v4.24.0. If the default mathlib cache is unavailable, this version supports `USE_FRO_CACHE=1 lake exe cache get`. The script builds the library, runs the regression examples and checks that each declaration in [Audit.lean](Audit.lean) depends only on `propext`, `Classical.choice` and `Quot.sound`.

For a second check, run the optional [kernel replay](scripts/Replay.lean) after the build.

~~~sh
lake env bash scripts/replay.sh
~~~

The script reads each library module's compiled declarations and submits them to Lean's kernel again in an environment containing only its imports. It rejects project axioms and incomplete proofs. Lean-generated executable companions to recursive definitions are excluded from replay. Set `JOBS=2` before the command to check two modules at a time.

## Provenance

This independent project was developed with OpenAI Codex assistance for the proof, implementation and documentation. It does not claim priority or endorsement by the paper's authors. For a pedagogical account of the original random-sign argument see [grh-workbook](https://github.com/ultronozm/grh-workbook/blob/main/20270106T020000--a-positive-function-with-zeros-at-the-nodes__workbook.tex). Original repository contributions are licensed under [Apache-2.0](LICENSE).
