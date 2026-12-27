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

## Regularity and particle geometry

[SharpCommonRegular](../FengWangKac/SharpCommonRegular.lean) constructs a spatially smooth representative $g$ of the smoothed system's first marginal, with continuity of every spatial derivative up to time zero. Set $s=g+\rho$ and $\phi=\nabla\log s-\nabla\log\rho$. The results [smder and smder_score](../FengWangKac/SharpCommonRegularity.lean) control the Gaussian moment of $s$ and, for each coordinate and ordered derivative $I$, the $L^r(s)$ norm of $h^{|I|+1}\partial_I\phi_i$ for every fixed $r\ge1$. The bounds are uniform when $Nh^2\le1$.

[SharpGeometryProjection](../FengWangKac/SharpGeometryProjection.lean) separates the four conserved affine modes from the residual controlled by the collision form. [SharpGeometrySubsample](../FengWangKac/SharpGeometrySubsample.lean) proves that the least eigenvalue of the weighted Gram matrix of any fixed subsample of $m$ labels is positive almost surely under the reference product. Its inverse moment of order $b>0$ is bounded uniformly for $m\ge8(b+4)$. The [compensating field](../FengWangKac/SharpGeometryParallel.lean) and its [divergence estimate](../FengWangKac/SharpGeometryAverage.lean) use a regularized inverse.

For the centered sums, [SharpGroupTest](../FengWangKac/SharpGroupTest.lean) proves a weighted second moment bound for a Hilbert space valued pair kernel under explicit conditional moment and likelihood hypotheses. [SharpDualEnvelope](../FengWangKac/SharpDualEnvelope.lean) proves the conditional envelope bounds on either side of the distance $N^{-1/2}$.

## First-marginal entropy inequality

For $r=g/\rho$ use the shifted entropy density $\rho[(1+r)\log((1+r)/2)-(r-1)]$. [SharpFirstScalar](../FengWangKac/SharpFirstScalar.lean) proves the supporting-plane bounds on its increments. [SharpFirstEntropy](../FengWangKac/SharpFirstEntropy.lean) proves that its integral $\mathcal H$ lies between $D_1/25$ and $D_1$.

[SharpFirstRealization](../FengWangKac/SharpFirstRealization.lean) chooses one weak score for the evolution and the power estimate. [SharpFirstCore](../FengWangKac/SharpFirstCore.lean) proves the entropy increment bound with a compact velocity cutoff. The [particle limit](../FengWangKac/SharpFirstParticleLimit.lean) uses absolute dissipation, inverse-square separation and fourth moments. The [reference limit](../FengWangKac/SharpFirstReferenceLimit.lean) uses domination by the reference density times a constant. The dominating integrals may depend on $N$ and $h$.

The resulting [Evolution.chain](../FengWangKac/SharpFirstChain.lean) holds for all $t\in[0,T]$ and has no velocity cutoff,

$$
\mathcal H(t)-\mathcal H(0)\le\int_0^t \mathrm{smoothedRate}(s)\,ds.
$$

The rate is the sum of the particle and reference fluxes tested against the two partial derivatives of the entropy density. [SharpFirstEvolution](../FengWangKac/SharpFirstEvolution.lean) proves that the required instantaneous upper estimate for this rate implies $D_1\le C_T/N^2$ by integration and Grönwall's inequality.

**Remaining step for the upper bound.** Prove the instantaneous estimate uniformly in the particle count. This requires the one-velocity coercive term, the cross derivative, the smoothing error and the centered pair fluxes, including the contribution of the four conserved directions.
