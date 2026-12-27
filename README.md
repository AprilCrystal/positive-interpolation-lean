# Positive interpolation in Lean 4

A deterministic proof of **Lemma 6.7 (Positive majorant)** in OpenAI, [*Artin holomorphy and positive interpolation*](https://github.com/openai/math/tree/main/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026), December 25, 2026 edition, p. 24.

[中文证明](docs/proof.zh.md) · [Lean theorem](PositiveInterpolation/Majorant.lean) · [Input assumptions](PositiveInterpolation.lean) · [Audit](Audit.lean)

## Result

For a symmetric discrete set of real frequencies with symmetric multiplicities satisfying (6.1), let $\delta>0$ be any lower bound on the absolute values of the nonzero frequencies. For every $b>0$ we construct a smooth real function $q$ with

```math
q(x)\ge e^{-b|x|},\qquad
\max_{k\le j}\sup_x e^{b|x|}|q^{(k)}(x)|
\le C(b,D,j)\exp\left(\frac{b\pi D\log 2}{\delta}\right).
```

Its bilateral Laplace transform with kernel $e^{zx}$ is analytic on $|\Re z| < b$ and vanishes at every nonzero $i\gamma$ to at least the prescribed order. There is no separation assumption between distinct nonzero frequencies. The full positive interpolation theorem remains a separate problem.

## Why the construction works

Start with $s(x)=1/\cosh(bx)$. For each positive frequency repeat the following operation according to its multiplicity, taking $h=\pi/(2\gamma)$.

```math
T_hf(x)=\cosh(bh)\frac{f(x+h)+f(x-h)}2.
```

The normalization makes $s\le T_hs\le \cosh^2(bh)s$. Positivity propagates these bounds through compositions. Each step costs at most $\min(2b|h|,b^2h^2)$ in the logarithm of the upper bound. Summing the linear estimate at low frequencies and the quadratic one at high frequencies gives the claimed dependence on $\delta$.

Take the increasing pointwise limit and smooth once with a scaled compactly supported bump. Removing the first step commutes with taking this limit and with smoothing. On the transform side this gives a factor $\cosh(bh)\cosh(zh)$ for each occurrence of a node. Any prescribed finite number of copies can be accounted for in a finite prefix.

## Contour interpolation and support

[中文证明与定量估计 · Lemmas 6.10 and 6.11](docs/clusters.zh.md)

The combined Lean theorem is [Contours.support](PositiveInterpolation/Contours.lean). It takes contour geometry, the two ordinary Cauchy identities, and a smooth input family with common weighted derivative bounds. It constructs both nonnegative functions and a shared correction at zero. The proof uses the supremum over all labels and all contour points, including zero in the set so empty label types are allowed.

* [Decay](PositiveInterpolation/Decay.lean) proves (6.6) by repeated integration by parts with an explicit constant independent of the labels. [Moments](PositiveInterpolation/Moments.lean) proves differentiability on the full open strip.
* **6.10, conditional on contour data.** [Cluster](PositiveInterpolation/Cluster.lean) proves the jet orders and (6.7) from [Control](PositiveInterpolation/Contour.lean), a [bounded boundary functional](PositiveInterpolation/Boundary.lean) and the ordinary Cauchy formula for the rescaled input near each node. The concrete rectangle functional and its Cauchy formula have not yet been instantiated. [Gaussian](PositiveInterpolation/Gaussian.lean), [ShiftLine](PositiveInterpolation/ShiftLine.lean) and [Invert](PositiveInterpolation/Invert.lean) prove the derivative bounds, rectangular line shift and exact Fourier inversion on the strip.
* **6.11, construction from the packet estimates.** [Scales](PositiveInterpolation/Scales.lean) verifies the shorter logarithmic windows with coefficient M + 3. Both retained and discarded terms have a summable inverse-square majorant. [OneStep](PositiveInterpolation/OneStep.lean) proves the support, positivity, smoothness, exact jet identities and derivative bounds, using the existence of packets as input. [Link](PositiveInterpolation/Link.lean) supplies those packets from the contour family and (6.6). The real correction at zero is shared across labels.
* [Moments](PositiveInterpolation/Moments.lean) proves the moment definition of a jet equals the complex derivative. [JetOrder](PositiveInterpolation/JetOrder.lean) and [JetSum](PositiveInterpolation/JetSum.lean) connect orders, translations, real parts and summation. [Cutoff](PositiveInterpolation/Cutoff.lean) provides a fixed smooth cutoff with uniform bounds, used by [Partition](PositiveInterpolation/Partition.lean) and [Step](PositiveInterpolation/Step.lean).

The constants are encoded explicitly. In Contours.support, N(l) bounds the input seminorm of order l. The internal packet estimates absorb the integration-by-parts constant into this bound. The output bounds are stated for every derivative order individually. Taking a finite maximum gives the seminorm estimates.

## Verify

Install [elan](https://github.com/leanprover/elan), then run from the repository root.

~~~sh
lake exe cache get
bash scripts/audit.sh
~~~

The toolchain and mathlib are pinned to v4.24.0. If the default mathlib cache is unavailable, this version supports `USE_FRO_CACHE=1 lake exe cache get`. The script builds the library, runs regression examples and checks that the audited theorems depend only on propext, Classical.choice and Quot.sound.

## Proof map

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
