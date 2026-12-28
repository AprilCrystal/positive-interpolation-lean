# 从节点到矩形轮廓

[原文](https://github.com/openai/math/blob/main/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf) 第 24–25 页，公式 (6.5) 与引理 6.8。一个簇里可以有许多任意靠近的节点。逐个避开节点容易多付一个 $`\log\log r_n`$。下面一次控制整簇的距离乘积，选高时只检查有限个等距点。

## 记号与目标

取 $`0 < a < b`$、$`R=4(b+1)`$、$`r_n=2+|n|`$。节点为 $`i\gamma`$，把节点集外的重数定义成零，假设 $`m_{-\gamma}=m_\gamma`$。局部计数条件 (6.1) 给出

```math
\sum_{\gamma\in[n,n+1]}m_\gamma\le D\log r_n,\qquad n\in\mathbb Z.
```

仅有非负整数对应的界也够用。把负区间反射到正半轴，右端的对数只会减小。特别地，每个单位区间只有有限个节点。

写 $`z=\sigma+iy`$，令

```math
u_\gamma(z)=\frac{z-i\gamma}{z+R-i\gamma},\qquad
U(z)=u_0(z)^{m_0}
\prod_{\gamma>0}\bigl(u_\gamma(z)u_{-\gamma}(z)\bigr)^{m_\gamma}.
```

式中乘积按正负频率配对。要选出 $`n\le h_n\le n+1/2`$，使得在半宽 $`a/2`$、上下边高度分别为 $`h_{n+1},h_n`$ 的每个矩形边界上，都有 $`1\le r_n^M |U(z)|`$。整数 $`M`$ 只依赖 $`a,b,D`$。

## 一个反复用到的计数估计

记 $`q_n(\gamma)=(2+|\gamma-n|)^{-2}`$。下面的界先对任意有限部分和证明，常数与截取方式无关。

```math
\sum_\gamma m_\gamma q_n(\gamma)\le L_D\log r_n .
```

将节点按 $`k=\lfloor\gamma\rfloor-n`$ 分组。第 $`k`$ 组内，$`r_k\le 2(2+|\gamma-n|)`$，且 $`r_{n+k}\le r_n r_k`$。所以该组贡献至多

```math
4D\,r_k^{-2}(\log r_n+\log r_k).
```

由于 $`\log r_n\ge 1/2`$，$`\log r_k\le 2\sqrt{r_k}`$，括号中的和至多为 $`5\sqrt{r_k}\log r_n`$。所以可以取

```math
L_D=20D\sum_{k\in\mathbb Z}(2+|k|)^{-3/2}.
```

这个级数收敛。取 $`n=0`$ 就得到下面无穷乘积所需的统一控制。

## 公式 (6.5) 为何要配对

在 $`|\sigma|\le b+1`$ 上，分母模平方减去分子模平方恰为 $`R^2+2R\sigma>0`$，故每个因子模至多为一。同样的估计在稍宽的开带 $`|\sigma| < 3(b+1)/2`$ 上也成立。单个因子与一的差一般只有 $`O(1/|\gamma|)`$。配对后一次项抵消，得到

```math
u_\gamma(z)u_{-\gamma}(z)-1
=\frac{-R(2z+R)}{(z+R-i\gamma)(z+R+i\gamma)}.
```

在带内任一紧集上，两个分母因子的模都至少为一，并且 $`2+|\gamma|\le (3+|z|)|z+R\pm i\gamma|`$。利用 $`|w^m-1|\le m|w-1|`$（$`|w|\le1`$），每个配对块与一的差由常数乘 $`m_\gamma q_0(\gamma)`$ 控制。上面的求和估计给出局部一致收敛。极限全纯，且 $`|U|\le1`$。若 $`|\sigma|\le b`$，以 $`z`$ 为心、半径为一的闭圆盘完全落在上述开带中。柯西估计直接给出 $`|U'(z)|\le1`$。

在非节点处各因子非零，且各块与一的差绝对可和，故乘积极限非零。这里绝对可和是关键，例如从某项起可用 $`|\log(1+w)|\le 2|w|`$ 控制对数级数。在节点处，单独提出包含它的那一块。余积仍局部一致收敛，在该点非零。被提出的块恰含 $`m_\gamma`$ 次简单零点，零频也只计算一次。这样同时得到全部零点和准确重数。

## 选高的有限差分方法

在 $`[n,n+1]`$ 内把节点按重数记为 $`\gamma_1,\ldots,\gamma_N`$。选高只在 $`[n+1/4,n+1/2]`$ 中进行。若 $`N=0`$，取左端点即可。否则令 $`v=n+1/4`$ 并考虑首一多项式

```math
P(X)=\prod_{j=1}^N \bigl(X-4N(\gamma_j-v)\bigr).
```

设 $`\Delta P(X)=P(X+1)-P(X)`$。一次差分使次数降一，首项系数乘以原次数。因此 $`\Delta^N P(0)=N!`$。另一方面，每作一次差分，绝对值至多是相邻两个值中较大者的两倍。所以有某个整数 $`0\le k\le N`$ 满足 $`2^N |P(k)|\ge N!`$。取 $`h_n=v+k/(4N)`$。由于指数级数中 $`N^N/N!\le e^N`$，

```math
\prod_{j=1}^{N}|h_n-\gamma_j|
\ge \frac{N!}{(8N)^N}
\ge (8e)^{-N}.
```

这一步允许重根。更重要的是，每个距离至多为一，因此删去任意一些因子后这个下界依然有效。它同时控制无穷乘积的所有有限截取。

## 从距离乘积到整条边

固定 $`n`$。先考虑竖边上的点，或下边 $`y=h_n`$ 上的点。这两种情况都有 $`|y-n|\le2`$。记 $`\rho=|z-i\gamma|`$、$`d=\min(a/2,1/4)>0`$。分两种情况，共用一个常数

```math
K=25R+2R^2(1+4/d)^2.
```

**远离该节点。** 当 $`\rho\ge d`$ 时，$`2+|\gamma-n|\le4+\rho\le(1+4/d)\rho`$。由分母模平方公式，

```math
|u_\gamma(z)|^{-2}
\le 1+\frac{2R^2}{\rho^2}
\le 1+K q_n(\gamma).
```

应用 $`\sqrt{1+t}\le e^t`$（$`t\ge0`$），得到

```math
1\le \exp(K q_n(\gamma))\,|u_\gamma(z)|.
```

**靠近该节点。** 当 $`\rho< d`$ 时，点必在水平边，且 $`\gamma\in[n,n+1]`$。这时 $`q_n(\gamma)\ge1/25`$。由 $`K\ge25R`$，便有 $`|z+R-i\gamma|\le1+R\le\exp(K q_n(\gamma))`$。因此

```math
|h_n-\gamma|\le \exp(K q_n(\gamma))\,|u_\gamma(z)|.
```

按重数相乘。竖边没有第二种情况，水平边的距离乘积至少为 $`(8e)^{-N}`$。借助计数估计，每个有限配对乘积 $`U_F`$ 都满足

```math
1\le \exp\bigl((K L_D+D\log(8e))\log r_n\bigr)\,|U_F(z)|.
```

取极限。上边用 $`n+1`$ 的下边估计，利用 $`r_{n+1}\le r_n^2`$，将指数加倍再向上取整即可。因此

```math
M=\left\lceil2\bigl(K L_D+D\log(8e)\bigr)\right\rceil,
\qquad |U(z)|\ge r_n^{-M}.
```

同一条水平边同时服务于相邻两个矩形。选高只用到节点与重数，所以这一组高度适用于所有 $`0 < a < b`$。整个过程无需知道节点间距或非零节点到原点的距离。这里的 $`M`$ 是一个可用的充分界。

## 与 Lean 证明对照

* [Counting](../PositiveInterpolation/Counting.lean) 从有限子集的计数界推出局部有限性和可数性。[Mass](../PositiveInterpolation/Mass.lean) 给出 $`L_D`$ 及其估计。
* [Pair](../PositiveInterpolation/Pair.lean) 对正频率取配对块，对零频取单因子，对负频率取一。[Product](../PositiveInterpolation/Product.lean) 证明局部一致收敛。[Divisor](../PositiveInterpolation/Divisor.lean) 的 `Window.Paired.formula65` 汇总全纯性、模界、精确零点重数和导数界。
* [Grid](../PositiveInterpolation/Grid.lean) 的 `monic_sample` 和 `distances` 证明有限差分选点。[Cuts](../PositiveInterpolation/Cuts.lean) 将界推广到所有有限截取。[Edge](../PositiveInterpolation/Edge.lean) 和 [EdgeProduct](../PositiveInterpolation/EdgeProduct.lean) 分别估计单个因子与乘积。
* [Rectangles](../PositiveInterpolation/Rectangles.lean) 的 `Window.lemma68` 给出一组高度和四条边上的一致估计。`Window.standardStrip` 把结果装入后续证明使用的 `StripData`，此时其中的隐常数为一。

[下一步读分簇插值和一次支撑构造](clusters.zh.md)
