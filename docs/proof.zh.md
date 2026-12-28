# 引理 6.7 的确定性证明

原文为 OpenAI 的 [Artin holomorphy and positive interpolation](https://github.com/openai/math/blob/main/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/paper.pdf)（2026-12-25），定义 6.1、6.2，定理 6.4 和第 24 页引理 6.7。形式化定理为 [positive_majorant](../PositiveInterpolation/Majorant.lean)。下文给出直观证明，末节说明 Lean 中的具体选择。

## 目标

设 $`b,D,\delta>0`$。对称实节点集 $`\Gamma`$ 有对称正整数重数，非零节点满足 $`|\gamma|\ge\delta`$，且

```math
\sum_{\gamma\in\Gamma\cap[u,u+1]}m_\gamma\le D\log(2+|u|).
```

求光滑实函数 $`q\ge e^{-b|x|}`$，使双边 Laplace 变换
$`\widehat q(z)=\int_{\mathbb R}e^{zx}q(x)\,dx`$
在每个非零节点 $`i\gamma`$ 至少有 $`m_\gamma`$ 阶零点，并满足

```math
\max_{0\le k\le j}\sup_x e^{b|x|}|q^{(k)}(x)|
\le C_{b,D,j}\exp(H_{b,D}/\delta).
```

零频无需消去。关键是高频时用步长的平方估计代价，低频时用步长的一次方保住对 $`1/\delta`$ 的线性对数界。

## 一步同时保住下界和消去频率

取 $`s(x)=1/\cosh(bx)`$，它介于 $`e^{-b|x|}`$ 与 $`2e^{-b|x|}`$ 之间。
对每个正节点重复 $`m_\gamma`$ 次步长 $`h=\pi/(2\gamma)`$，按任意顺序排成序列，有限时末尾补零。令

```math
T_h f(x)=\cosh(bh)\frac{f(x+h)+f(x-h)}2 .
```

每步的变换乘子为 $`\cosh(bh)\cosh(zh)`$，它在 $`\pm i\gamma`$ 为零。
归一化系数 $`\cosh(bh)`$ 的作用从下面的恒等式看得最清楚。写 $`u=bx,v=bh`$，则

```math
\frac{T_h s(x)}{s(x)}
=\frac{\cosh^2u\cosh^2v}{\cosh^2u+\sinh^2v}
\in[1,\cosh^2v].
```

分母来自 $`\cosh(u+v)\cosh(u-v)`$。分子减去分母为 $`\sinh^2u\sinh^2v\ge0`$。
从 $`F_0=s`$ 开始，取 $`F_n=T_{h_0}\cdots T_{h_{n-1}}s`$。算子保序、线性，所以

```math
s\le F_n\le F_{n+1},\qquad
F_n\le s\prod_{k=0}^{n-1}\cosh^2(bh_k).
```

## 一致常数

由 $`\cosh v\le e^{|v|}`$ 和 $`\cosh v\le e^{v^2/2}`$（后者可逐项比较幂级数），每步的对数代价至多 $`\min(2|v|,v^2)`$。
在 $`(0,1]`$ 中计重至多 $`D\log 2`$ 个节点，每个代价至多 $`b\pi/\delta`$。
在 $`(n,n+1]`$ 中，取正整数 $`n`$，每个代价至多 $`b^2\pi^2/(4n^2)`$。因此所有部分积都不超过 $`e^B`$，其中

```math
B=\frac{b\pi D\log 2}{\delta}
+\frac{b^2\pi^2D}{4}\sum_{n=1}^{\infty}\frac{\log(n+2)}{n^2}.
```

级数由 $`\log(n+2)=O(\sqrt n)`$ 收敛。于是 $`F=\lim F_n`$ 可测且
$`e^{-b|x|}\le F(x)\le2e^B e^{-b|x|}`$。无需假设相邻节点有正的统一间隔。

## 一次光滑化处理所有导数

固定非负光滑函数 $`\rho`$，支撑于 $`[-1,1]`$，积分为一。取
$`q=e^b(\rho*F)`$。三角不等式给出 $`q(x)\ge e^b e^{-b(|x|+1)}`$。
将导数移到紧支撑核上（在每个紧区间上用有界的核导数与可积的 $`F`$ 支配），得到

```math
e^{b|x|}|q^{(k)}(x)|\le 2 e^{2b+B}\|\rho^{(k)}\|_1 .
```

所以可取 $`H_{b,D}=b\pi D\log 2`$，与导数阶数无关。

## 零点不会在极限中丢失

在 $`|\Re z| < b`$ 的任意紧子集，取 $`a=\max|\Re z| < b`$。
第 $`\ell`$ 阶变换导数的被积函数由 $`2e^B|x|^\ell e^{-(b-a)|x|}`$ 一致支配，故可在积分号下求导并对 $`F_n`$ 取极限。
固定非零节点，其全部副本都在某个有限前缀中。此后
$`\widehat F_n(z)=\widehat s(z)\prod_{k=0}^{n-1}\cosh(bh_k)\cosh(zh_k)`$
的前 $`m_\gamma`$ 个导数（从零阶起）在 $`i\gamma`$ 都为零，极限亦然。
最后由绝对可积性和 Fubini 定理，
$`\widehat q=e^b\widehat\rho\,\widehat F`$。乘上整函数保留这些零点及至少所要求的重数。证毕。

## 与 Lean 证明逐项对照

Lean 中用 $`m:\mathbb R\to\mathbb N`$ 表示重数，在节点集以外取零。[单位区间计数](../PositiveInterpolation/Counting.lean)先给出局部有限性，再给出可数性。把每个正节点的各个副本分别编码到自然数中，空余位置对应恒等算子。因而无需单独讨论空集或有限集。

### 计数

程序按 $`\lfloor\gamma\rfloor`$ 分组，低频组为 $`(0,1)`$，高频组为 $`[n,n+1)`$。同一闭区间估计仍然适用。由 $`\log(2+n)\le4\sqrt n`$ 得高频代价上界

```math
B_1=4D(b\pi/2)^2\sum_{n=1}^{\infty}n^{-3/2}.
```

### 光滑化

把 $`e^b`$ 并入核，写作 $`K=e^b\rho`$。紧支撑保证下列常数有限。

```math
C(b,D,j)=2e^{B_1}\sum_{k=0}^j\int_{\mathbb R}|K^{(k)}(t)|e^{b|t|}\,dt.
```

### 重数

记 $`q_h`$ 为整个步长序列产生的光滑函数。删去第一项后的序列记为 $`\tau h`$。由于每步只涉及两个平移，逐点极限及卷积都与第一步交换，所以

```math
q_h=T_{h_0}q_{\tau h}.
```

由指数衰减，带内各变换均解析。每取出一步就得到一个解析因子 $`\cosh(bh_0)\cosh(zh_0)`$。在目标节点，每遇到一个对应副本，解析零点阶数就至少增加一。所有副本都出现在某个有限前缀中，从而得到要求的重数。这里无需交换高阶导数与序列极限。

[继续读公式 (6.5) 与引理 6.8](product.zh.md)
