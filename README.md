# Positive interpolation in Lean 4

Lean 4 proofs for three lemmas from §6 of OpenAI, [*Artin holomorphy and positive interpolation*](https://github.com/openai/math/tree/main/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026), December 25, 2026 edition, pp. 24–27.

| Result | Lean entry point | 中文证明 |
|---|---|---|
| 6.7 · Deterministic positive majorant | [positive_majorant](PositiveInterpolation/Majorant.lean) | [正函数与指定零点](docs/proof.zh.md) |
| 6.10 · Interpolation on one contour | [Window.lemma610](PositiveInterpolation/Seminorm.lean) | [高斯因子与分簇插值](docs/clusters.zh.md) |
| 6.11 · One support step | [Window.lemma611](PositiveInterpolation/Seminorm.lean) | [截断与导数损失](docs/clusters.zh.md) |

All entry points are under `PositiveInterpolation`. Import `PositiveInterpolation` to use them. [Audit.lean](Audit.lean) lists the checked declarations.

**Scope.** The proof of 6.7 starts from [node data](PositiveInterpolation.lean). Lemmas 6.10 and 6.11 take the preceding results (6.5) and Lemma 6.8 as [StripData](PositiveInterpolation/Levels.lean). The general infinite product and the choice of heights are outside these three proofs. Both Cauchy formulas, the cluster assignment and the norm bounds are proved in Lean. The full iteration in Theorem 6.4 is a separate problem.

## Lemma 6.7

For a symmetric discrete set of real frequencies with symmetric multiplicities satisfying (6.1), let $\delta>0$ be any lower bound on the absolute values of the nonzero frequencies. For every $b>0$ we construct a smooth real function $q$ with

```math
q(x)\ge e^{-b|x|},\qquad
\max_{k\le j}\sup_x e^{b|x|}|q^{(k)}(x)|
\le C(b,D,j)\exp\left(\frac{b\pi D\log 2}{\delta}\right).
```

Its bilateral Laplace transform with kernel $e^{zx}$ is analytic on $|\Re z| < b$ and vanishes at every nonzero $i\gamma$ to at least the prescribed order. There is no separation assumption between distinct nonzero frequencies.

## Why the construction works

Start with $s(x)=1/\cosh(bx)$. For each positive frequency repeat the following operation according to its multiplicity, taking $h=\pi/(2\gamma)$.

```math
T_hf(x)=\cosh(bh)\frac{f(x+h)+f(x-h)}2.
```

The normalization makes $s\le T_hs\le \cosh^2(bh)s$. Positivity propagates these bounds through compositions. Each step costs at most $\min(2b|h|,b^2h^2)$ in the logarithm of the upper bound. Summing the linear estimate at low frequencies and the quadratic one at high frequencies gives the claimed dependence on $\delta$.

Take the increasing pointwise limit and smooth once with a scaled compactly supported bump. Removing the first step commutes with taking this limit and with smoothing. On the transform side this gives a factor $\cosh(bh)\cosh(zh)$ for each occurrence of a node. Any prescribed finite number of copies can be accounted for in a finite prefix.

## Lemmas 6.10 and 6.11

The nodal function is holomorphic and bounded by one on the strip of half-width b + 1. Each rectangle has half-width a/2 and is cut at heights between n and n + 1/2. Its boundary must satisfy the polynomial lower bound on the nodal function from Lemma 6.8. [Example.model](PositiveInterpolation/Example.lean) constructs these data for a zero of arbitrary multiplicity at the origin. The same file applies both lemmas to a triple zero, including a support step on the closed right half-line.

* [Box](PositiveInterpolation/Box.lean) integrates along four oriented edges. [Extension](PositiveInterpolation/Extension.lean) extends the functional and proves agreement on continuous boundary values. [Winding](PositiveInterpolation/Winding.lean) proves the integral of the simple pole is constant in the interior. [Normalize](PositiveInterpolation/Normalize.lean) bounds its modulus from below using just the right edge. [CauchyBox](PositiveInterpolation/CauchyBox.lean) proves the interior and exterior Cauchy identities.
* [Levels](PositiveInterpolation/Levels.lean) assigns each node to exactly one cluster and derives the derivative bound on the smaller strip. [Cluster](PositiveInterpolation/Cluster.lean) factors out a Gaussian and proves the required vanishing orders. [ShiftLine](PositiveInterpolation/ShiftLine.lean) and [Invert](PositiveInterpolation/Invert.lean) give the spatial decay and Fourier inversion. [Interpolation](PositiveInterpolation/Interpolation.lean) proves (6.7) uniformly in the center and label.
* [Decay](PositiveInterpolation/Decay.lean) proves (6.6) by integration by parts. [Scales](PositiveInterpolation/Scales.lean) reduces the logarithmic window coefficient from M + 5 to M + 3. Both sums have a common inverse-square majorant. This gives the derivative loss below, with no claim of optimality.

```math
k=\lceil M+2+(a+B)C(M+3)\rceil.
```

[OneStep](PositiveInterpolation/OneStep.lean) constructs the nonnegative functions using a common zero-frequency correction for all labels. [Support](PositiveInterpolation/Support.lean) and [Seminorm](PositiveInterpolation/Seminorm.lean) express the final result in complex derivatives and weighted sup norms as in Definition 6.1. The retained part uses the input seminorm of order j + k. The remainder uses order max(0, j − 1). The constants are explicit functions of the strip, density and contour parameters and the derivative order.

## Verify

Install [elan](https://github.com/leanprover/elan), then run from the repository root.

~~~sh
lake exe cache get
bash scripts/audit.sh
~~~

The toolchain and mathlib are pinned to v4.24.0. If the default mathlib cache is unavailable, this version supports `USE_FRO_CACHE=1 lake exe cache get`. The script builds the library, runs regression examples and checks that the audited theorems depend only on propext, Classical.choice and Quot.sound.

## Proof map for Lemma 6.7

| File | Mathematical step |
|---|---|
| [Kernel](PositiveInterpolation/Kernel.lean) | Hyperbolic identities and two cost estimates |
| [Limit](PositiveInterpolation/Limit.lean) | Monotone finite stages, bounded limit and tail identity |
| [Smooth](PositiveInterpolation/Smooth.lean) | Compact convolution, lower bound and all derivatives |
| [Laplace](PositiveInterpolation/Laplace.lean) | Absolute convergence, complex differentiation and multiplier |
| [Zeros](PositiveInterpolation/Zeros.lean) | Multiplicity via mathlib's analytic order |
| [Density](PositiveInterpolation/Density.lean) | Unit interval estimates and summable high-frequency tail |
| [Nodes](PositiveInterpolation/Nodes.lean) | Enumeration of the positive nodes with repetitions |
| [Majorant](PositiveInterpolation/Majorant.lean) | Uniform constants and the existence theorem |

Multiplicities are encoded by a function on the real line, zero off the node set. The adapter in the root module uses (6.1) for finite subsets of each closed unit interval. The proof only uses intervals starting at nonnegative integers. The construction is noncomputable in Lean and uses classical choice for enumeration.

## Provenance

This independent project was developed with OpenAI Codex assistance for the proof, implementation and documentation. It does not claim priority or endorsement by the paper's authors. For a pedagogical account of the original random-sign argument see [grh-workbook](https://github.com/ultronozm/grh-workbook/blob/main/20270106T020000--a-positive-function-with-zeros-at-the-nodes__workbook.tex). Original repository contributions are licensed under [Apache-2.0](LICENSE).
