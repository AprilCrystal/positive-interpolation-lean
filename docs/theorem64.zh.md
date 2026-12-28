# 定理 6.4　带支撑条件的正 Hermite 插值

[原文](https://github.com/openai/math/blob/main/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf) 第 22–23 页定义问题，第 27–28 页完成迭代。完整的 Lean 陈述见 [Theorem64.lean](../PositiveInterpolation/Theorem64.lean)。先读[正函数构造](proof.zh.md)、[配对乘积与选高](product.zh.md)和[分簇插值与截断](clusters.zh.md)即可得到本文使用的单步结论。

## 要求

原文取非空有限标签集 $`J`$。这里允许任意标签集，只要求下列半范数对全体标签一致有界。空标签集的半范数约定为零。对 $`h\in J`$，记

```math
\widehat f(z,h)=\int_{\mathbb R}e^{zx}f(x,h)\,dx,
\qquad
\|f\|_{a,j}=\sup_{i\le j,\,x,\,h} e^{a|x|}|\partial_x^i f(x,h)|.
```

固定 $`0 < a < B`$，给定实光滑函数族 $`f`$，其所有 $`a`$ 半范数有限。重数 $`m_\gamma=m_{-\gamma}\in\mathbb N`$，在节点集外为零，并满足 (6.1)，即某个固定 $`D>0`$ 使

```math
\sum_{\gamma\in [u,u+1]}m_\gamma\le D\log(2+|u|)\qquad(u\in\mathbb R).
```

非零频率的绝对值至少为 $`\delta>0`$。这样的 $`\delta`$ 总存在，因为原点附近只有有限个节点。闭集 $`E`$ 满足 (6.2)，即对每个 $`L\ge1`$，它包含某个长度为 $`L`$ 的闭区间，中心 $`u`$ 满足 $`|u-T|\le CL`$，其中 $`C\ge1`$。

要找一个支撑于 $`E`$ 的非负实光滑函数族 $`P`$，所有 $`B`$ 半范数有限，且对每个 $`j < m_\gamma`$ 有

```math
\partial_z^j(\widehat P-\widehat f)(i\gamma,h)
=\begin{cases}
0 & \gamma\ne0,\\
c_j & \gamma=0.
\end{cases}
```

这里 $`c_j`$ 是与标签无关的实数。在零频处允许这一项，是因为原函数的积分可能为负。我们还要对所有阶数使用同一个 $`P`$，并控制每一阶所需的输入导数。

## 只在零阶要求收缩

先取 $`T=0`$。按引理 6.11 固定

```math
b=B+4+8aC,\quad H=b\pi D\log2,\quad p=(a+B)C,
\quad k=\lceil M+2+p(M+3)\rceil .
```

其中 $`M`$ 取[引理 6.8 中的显式上界](product.zh.md)。和原文一样，$`k`$ 只依赖 $`a,B,C,D`$。窗口对数项的系数由 $`M+5`$ 降至 $`M+3`$，比较时固定同一个轮廓指数 $`M`$。设 $`K_j\ge0`$ 同时控制引理 6.11 的两条界。它只依赖 $`a,B,C,D,j`$。取

```math
A_0=1+2K_0,\qquad A=A_0+H/\delta.
```

从 $`f_0=f`$ 开始。第 $`\ell`$ 步把 $`f_\ell`$ 换成 $`P_\ell+f_{\ell+1}`$。两项都非负，保留部分 $`P_\ell`$ 支撑在 $`E`$ 内。这里要求它们的和与 $`f_\ell`$ 的指定变换数据相同，零频允许一个公共实修正。函数值本身可以改变。记 $`N_{\ell,j}=\|f_\ell\|_{a,j}`$。单步结论给出

```math
N_{\ell+1,j}\le K_j e^{-A_0}N_{\ell,\max(0,j-1)},
\qquad
\|P_\ell\|_{B,j}\le K_j e^{H/\delta+pA}N_{\ell,j+k}.
```

**不必分别选取高阶收缩率。** 令 $`L_0=1`$，$`L_{j+1}=1+2K_{j+1}L_j`$。我们有统一的几何界

```math
N_{\ell,j}\le 2^{-\ell}L_j N_{0,j}.
```

零阶用 $`K_0 e^{-A_0}\le1/2`$。从 $`j`$ 到 $`j+1`$，当 $`\ell=0`$ 时用 $`L_{j+1}\ge1`$；对于下一步直接代入已知的低一阶界，

```math
N_{\ell+1,j+1}\le K_{j+1}2^{-\ell} L_j N_{0,j}
\le 2^{-(\ell+1)} L_{j+1} N_{0,j+1}.
```

关键在于余项估计会降低阶数。即使 $`K_j`$ 随阶数增长很快，也只影响前面的常数。整个迭代只在估计保留部分时用到一次 $`k`$。

## 求和与插值数据

取 $`P=\sum_{\ell\ge0}P_\ell`$。每一阶导数都有可求和的一致控制，故可逐阶求导。每项非负并且在闭集 $`E`$ 外为零，极限亦然。取直到 $`j`$ 阶为止的加权上确界，几何级数给出

```math
\|P\|_{B,j}\le 2K_j L_{j+k}e^{pA_0}
\exp\left(\frac{(1+p)H}{\delta}\right)\|f\|_{a,j+k}.
```

对固定节点与指定阶数，取变换导数就是对 $`x^j e^{i\gamma x}`$ 积分。该泛函由零阶半范数控制，因为 $`\int |x|^j e^{-a|x|}\,dx`$ 有限。因此保留项和余项的数据都绝对可求和。把这个泛函记作 $`\Lambda`$，把第 $`\ell`$ 步相应的修正记作 $`e_\ell`$。于是

```math
e_\ell=\Lambda(P_\ell)+\Lambda(f_{\ell+1})-\Lambda(f_\ell).
```

右边三列均绝对可和，故修正级数收敛，且

```math
\sum_{\ell\ge0}e_\ell=\Lambda(P)-\Lambda(f_0).
```

非零频率处每个 $`e_\ell=0`$。在零频，每步多出的实数与标签无关，求和后仍然如此。

## 把中心平移回去

对 $`g(x,h)=f(T+x,h)`$ 和 $`E-T`$ 应用中心为零的结论，得到 $`Q`$。取 $`P(x,h)=Q(x-T,h)`$，它的支撑落在 $`E`$，且 $`P(T+\cdot,h)=Q(\cdot,h)`$。由三角不等式，

```math
\|g\|_{a,j}\le e^{a|T|}\|f\|_{a,j}.
```

变换之差乘上 $`e^{zT}`$，因此非零节点处的零点阶数保持不变。零频修正由乘积求导公式变成 $`\sum_{r=0}^j\binom jr T^{j-r} c_r`$，依然为实数且对每个标签相同。最终得到 (6.4)，并保留原文注 6.12 的指数依赖，

```math
\|P(T+\cdot,\cdot)\|_{B,j}
\le C_j\exp\left(\frac{(1+(a+B)C)H}{\delta}\right)
e^{a|T|}\|f\|_{a,j+k}.
```

此处 $`C_j=2K_j L_{j+k}e^{pA_0}`$，仅依赖 $`a,B,C,D,j`$。$`k`$ 与 $`\delta`$、节点间最小距离、支撑集、中心、标签与输入均无关。

## 两个可检验的例子

**整数格点与平移。** 每个整数都指定正重数 $`q`$。闭单位区间至多含两个整数，故可取 $`D=4q`$ 和 $`\delta=1`$。右半线 $`[T,\infty)`$ 中的 $`[T,T+L]`$ 给出 $`C=1`$。定理同时匹配正、负整数频率的前 $`q`$ 项数据；原点的 $`q`$ 个修正对所有标签相同。左半线也满足同一条件。

**频率越来越近，支撑中的空隙越来越大。** 对每个非负整数 $`n`$，取两个正频率以及它们的相反数，

```math
x_n=n+\tfrac14,\qquad y_n=x_n+\tfrac{1}{4(n+1)}.
```

仍然给每个频率重数 $`q`$。没有统一的正间距，因为 $`y_n-x_n\to0`$。然而 $`x_n,y_n`$ 都严格落在 $`(n,n+1)`$ 内，整数起点的单位区间中仍然至多有两个节点。因此证明中需要的计数界可取 $`D=4q`$，到零的距离可取 $`\delta=1/4`$。这次没有零频修正。

把支撑限制在原文定义 6.3 的例子

```math
E=\bigcup_{m\ge0}[4^m,2\cdot4^m].
```

这些闭区间构成局部有限族，故并集为闭集。相邻区间之间空出长度 $`2\cdot4^m`$。给定 $`L\ge1`$，取 $`4^m\le L < 4^{m+1}`$。从 $`4^{m+1}`$ 开始向右取长 $`L`$ 的区间，仍落在 $`E`$ 内，其中心不超过 $`4L+L/2`$。所以 $`T=0,C=5`$ 可用，定理同时处理这两种间距。


## 指数依赖能否去掉

注 6.12 的下界有一个不必取极限的证明。只看一个标签，取 $`E=\mathbb R`$、$`T=0`$ 和两个单节点 $`\pm\delta`$，其中 $`0 < \delta\le1`$。总共只有两个点，故 $`D=4`$ 可用于整个族。固定非负的光滑函数 $`\rho`$，支撑于 $`[-1,1]`$ 且积分为一，取 $`f=-2\rho`$。对支撑上的每个 $`x`$ 都有

```math
\cos(\delta x)\ge 1-\tfrac12(\delta x)^2\ge\tfrac12.
```

所以 $`\Re\widehat f(i\delta)\le-1`$。对任一非负插值函数 $`P`$，只有 $`|x|\ge s=\pi/(2\delta)`$ 处能够贡献负值。于是

```math
1\le -\Re\widehat P(i\delta)
\le \int_{|x|\ge s}P(x)\,dx
\le \frac2B e^{-Bs}\|P\|_{B,0}.
```

即 $`\|P\|_{B,0}\ge (B/2)\exp(B\pi/(2\delta))`$。输入函数和所需导数阶数都不变，故最坏情形下对 $`1/\delta`$ 的指数依赖无法消去。这个论证不确定指数的最优系数。


## 与 Lean 证明对照

* [Theorem64](../PositiveInterpolation/Theorem64.lean) 有两个入口。`theorem64` 接受任意有效的 $`\delta`$。`theorem64_of_intervals` 只给定对称性与 (6.1)，先推出可用的 $`\delta`$，再给出所有插值结论。两者均用变换之差的复导数表述 (6.3)。
* [Contraction](../PositiveInterpolation/Contraction.lean) 的 `triangular` 是统一几何界。[Iteration](../PositiveInterpolation/Iteration.lean) 指定 $`A,k`$ 和指数系数，逐步调用 `lemma611`。[SmoothSum](../PositiveInterpolation/SmoothSum.lean) 负责逐阶求导与变换，[Passage](../PositiveInterpolation/Passage.lean) 证明求和与修正恒等式。
* [Translation](../PositiveInterpolation/Translation.lean) 直接在积分内展开 $`(x+T)^j`$。实数二项式和 `shiftCorrection` 给出新的公共修正。
* [Lattice](../PositiveInterpolation/Lattice.lean) 和 [Sparse](../PositiveInterpolation/Sparse.lean) 给出两个无穷节点例子。[Sharpness](../PositiveInterpolation/Sharpness.lean) 的 `lower64` 给出任一非负插值函数必付的下界，`two_sided64` 把上下两界应用到同一个两节点问题。
