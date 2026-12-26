# Local relative entropy for the Landau particle system

Write $D_k=H(F_{N,k}\mid f^{\otimes k})$ for the **total** entropy of a block. Thus $D_k=kH_k$ in the notation used for the original paper. The target on a fixed interval $[0,T]$ is

$$
\sup_{0\le t\le T}D_k(t)\le K_T(k/N)^2,\qquad
\sup_{0\le t\le T}\lVert F_{N,k}(t)-f_t^{\otimes k}\rVert_1
\le \sqrt{2K_T}\,k/N.
$$

The proof currently reduces these estimates to a bound for the first marginal of an auxiliary system. The matching lower bound is a separate question.

## Static reduction

[SharpLocal](../FengWangKac/SharpLocal.lean) proves that for exchangeable densities on velocity space, a positive reference density and a finite entropy pair, the bound

$$
\int f^{\otimes N}\left(F_N/f^{\otimes N}\right)^p\le M,\qquad p>1
$$

implies

$$
0\le D_k-kD_1\le C(p,M) k(k-1)/N^2,\qquad 1\le k\le N.
$$

The constant is chosen before the density, the reference and the particle counts. The pair estimate used in the proof is itself a theorem in that file. The bound separates the contribution of correlations from that of a single marginal. For $k=1$ it is an identity, so it provides no upper bound for $D_1$.

## Evolution and smoothing

[SharpTailOriginal](../FengWangKac/SharpTailOriginal.lean) proves a common power estimate for the original and smoothed master equations under the initial assumptions and solution class of the original paper. One exponent $1<p<2$ works for all particle counts and all radii $0<h\le1$. [GlobalPowerEstimate](../FengWangKac/SharpTailCommon.lean) records both a moment bound at every time and an integrated collision cost. The smoothed solution is constructed and unique in the weak density class.

[SharpSmoothLocalRates](../FengWangKac/SharpSmoothLocalRates.lean) combines this estimate with the static reduction, the smoothing comparison and Pinsker's inequality. Its remaining input [SmoothFirstBound](../FengWangKac/SharpSmoothLocalFirst.lean) asks for $D_1(P_t\mid\rho_t)\le D/N^2$ at $h=N^{-1/2-\eta}$ for all sufficiently large $N$. Here $P$ starts from the product of the smoothed initial profile and $\rho_t$ is the smoothing of $f_t$. The constants and the large-particle threshold must be uniform in the solutions. The proof handles the smaller counts separately.

## First-marginal argument in progress

For $r=P_1/\rho$ use the shifted entropy density $\rho[(1+r)\log((1+r)/2)-(r-1)]$. [SharpFirstScalar](../FengWangKac/SharpFirstScalar.lean) proves the supporting-plane bounds on its increments. [SharpFirstEntropy](../FengWangKac/SharpFirstEntropy.lean) proves that its integral lies between $D_1/25$ and $D_1$, including for representatives defined only almost everywhere. [SharpFirstComparison](../FengWangKac/SharpFirstComparison.lean) treats the power dissipation as integrable forcing in the Grönwall argument.

To finish the upper bound one needs the evolution inequality for the shifted entropy, with uniform control of the one-particle terms and of the centered pair flux. The reduction alone does not establish that inequality.
