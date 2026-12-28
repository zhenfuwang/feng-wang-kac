# Local relative entropy for the Landau particle system

Write $D_k=H(F_{N,k}\mid f^{\otimes k})$ for the **total** entropy of a block. Thus $D_k=kH_k$ in the notation used for the original paper. The upper bound on a fixed interval $[0,T]$ is

$$
\sup_{0\le t\le T}D_k(t)\le K_T(k/N)^2,\qquad
\sup_{0\le t\le T}\lVert F_{N,k}(t)-f_t^{\otimes k}\rVert_1
\le \sqrt{2K_T}\,k/N.
$$

[Sharp.local_rate_of_sobolev](../FengWangKac/SharpSobolevRate.lean) proves both inequalities with $K_T$ chosen from $L_0,L_1,L_2,T$ before the solutions, particle count or marginal order. The result holds for all $1\le k\le N$, including $N=1$. [LocalRates](../FengWangKac/SharpSmoothLocalRates.lean) contains the pointwise bounds, finite entropy pairs and actual suprema.

[Sharp.rates_from_law](../FengWangKac/SharpSobolevFullRate.lean) constructs both flows directly from the initial law. The two estimates above and the bound $H_N\le K_T/N$ hold on every finite interval for the same trajectories. [LocalRates.finite](../FengWangKac/SharpFullMarginal.lean) uses the identity of the full marginal with the original density, including the integral over the empty block. This argument gives a finite constant for each horizon. The stronger time dependence $A\exp(CT)$ for classical initial data comes from a separate argument.

For the uniqueness statement, the Landau solution is nonnegative and jointly continuous up to time zero. It is smooth for $t>0$, has locally bounded mass and density, and satisfies the scalar Landau equation for positive times. The alternative theorem [local_rate_of_sobolev_continuity](../FengWangKac/SharpSobolevRate.lean) uses continuity in $C_0$ and $L^1$ instead of the joint continuity and local bounds. [SobolevData.unique](../FengWangKac/SharpSobolevUniqueness.lean) compares any two solutions in the first class with a common sequence of first marginals. Their limit identifies the two densities at every time, including when the initial traces agree only almost everywhere. On the particle side, [SobolevData.exists_unique_kac](../FengWangKac/SharpSobolevKac.lean) constructs the weak solution and proves uniqueness in the full weak class. The estimate allows equality with the product law almost everywhere at time zero.

## Initial regularity and uniformity

For the classical data of the original paper, [rates_from_initial](../FengWangKac/SharpLocalFromInitial.lean) constructs both equations' solutions and establishes the full and local estimates for the same pair. [optimal_from_initial](../FengWangKac/SharpOptimalFromInitial.lean) supplies the matching lower bounds for anisotropic Gaussian data and includes the example with an exponentially growing likelihood second moment.

[SobolevData](../FengWangKac/SharpSobolevData.lean) requires a strictly positive probability density with zero momentum, energy three and upper bound $L_0\exp(-|v|^2/L_0)$. [SobolevLaw](../FengWangKac/SharpSobolevLaw.lean) only requires positivity and Gaussian control almost everywhere and makes local integrability of the logarithm explicit. By [Lebesgue differentiation](../FengWangKac/SharpSobolevApproximation.lean), the mollified logarithms converge almost everywhere. Uniform local derivative bounds make them Cauchy at every point and give a [continuous representative](../FengWangKac/SharpSobolevRepresentative.lean). Its exponential has the same moments and product laws. The weak derivatives agree because the logarithms agree almost everywhere. [WeakLog](../FengWangKac/SharpSobolevWeak.lean) tests the first and second derivatives of $\log f_0$ against every smooth compactly supported scalar test, in arbitrary directions. The fields obey the weighted bounds $L_1\langle v\rangle$ and $L_2\langle v\rangle^2$ almost everywhere, with the operator norm for the Hessian.

1. [Convolution](../FengWangKac/SharpSobolevBounds.lean) moves both derivatives to smooth kernels. A [quadratic remainder](../FengWangKac/SharpSobolevTaylor.lean) identifies subsequential limits of the gradients. Applying this at two points and [exponentiating](../FengWangKac/SharpSobolevDensity.lean) gives a weighted local Lipschitz estimate for the density gradient.
2. [InitialControl](../FengWangKac/InitialControl.lean) retains just the estimates used for parabolic comparison. [Centered differences](../FengWangKac/InitialSharpDifference.lean) give the [upper trace](../FengWangKac/InitialHessianBound.lean) for the Hessian ratio. Its [positive-time propagation](../FengWangKac/HigherTrace.lean) uses no pointwise values of the initial second derivatives.
3. The [Gaussian envelopes](../FengWangKac/SharpControlGaussian.lean) and [flux bounds](../FengWangKac/SharpControlFlow.lean) give [common classical data](../FengWangKac/SharpControlSlices.lean) for every sufficiently early positive time. Only the length of this interval depends on the solution. [local_rate_of_data](../FengWangKac/SharpDataRate.lean) uses upper bounds for initial entropy and Fisher information, so its constants work for all these slices.
4. For each $\delta>0$ in this interval, [time translation](../FengWangKac/SharpSliceShift.lean) compares the particle law started at $f_\delta^{\otimes N}$ with $f_{t+\delta}^{\otimes k}$. [Convergence of products](../FengWangKac/SharpSliceProducts.lean) and [$L^1$ contraction](../FengWangKac/SharpSliceTransport.lean) yield convergence of each marginal. [Lower semicontinuity](../FengWangKac/SharpSliceEntropy.lean) passes the entropy bound to the limit at fixed $N,k,t$. [Taking suprema](../FengWangKac/SharpSliceLimit.lean) then gives the asserted uniform estimates.

The earlier [sharp_local_rate](../FengWangKac/SharpLocalUpper.lean) remains available for the original paper's hypotheses. The [matching lower bounds](#matching-lower-bounds) below give optimality for anisotropic Gaussian data.

## Static reduction

The [static proposition](../FengWangKac/SharpBorelTheorem.lean) holds on **any standard Borel space**. For any probability measure $\mu$ on the space and any exchangeable law $P\ll\mu^{\otimes N}$, write $R=dP/d\mu^{\otimes N}$ and $D_k=D(P_k\mid\mu^{\otimes k})$. For $p=1+\delta>1$ the hypothesis

$$
\int R^p\,d\mu^{\otimes N}\le M
$$

implies

$$
0\le D_k-kD_1\le C(p,M) k(k-1)/N^2,\qquad 1\le k\le N.
$$

The constant is chosen before the space, law, reference and particle counts. [Borel.static_kl](../FengWangKac/SharpBorelTheorem.lean) uses Mathlib's KL divergence and the extended integral of the Radon–Nikodym power. [All projected divergences are finite](../FengWangKac/SharpBorelDivergence.lean), including the full one. [Borel.static_entropy](../FengWangKac/SharpBorelStatic.lean) is the equivalent likelihood formulation.

The [pair bound and velocity-space inequality](../FengWangKac/SharpLocal.lean) supply the quantitative constants. To transfer them, [embed the source and target into the real line](../FengWangKac/SharpBorelTransport.lean) and apply the [probability integral transform](../FengWangKac/SharpUniformCdf.lean) followed by the [generalized inverse](../FengWangKac/SharpInverseCdf.lean). The source can be the Maxwellian. The target may have atoms. Sampling each coordinate independently pulls the likelihood back to the velocity space. [Integration over the remaining labels](../FengWangKac/SharpBorelMarginal.lean) commutes with this operation and preserves each block entropy exactly. [Multiplication by the reference product](../FengWangKac/SharpBorelIdentity.lean) gives the density formulation used by the pair bound.

The estimate is uniform in the choice of probability space. The bound separates the contribution of correlations from that of a single marginal. For $k=1$ it is an identity, so it provides no upper bound for $D_1$.

## Evolution and smoothing

[Sharp.powers_from_law](../FengWangKac/SharpLawPowers.lean) constructs a single global reference flow from an initial law with weak logarithmic derivatives. It also constructs the original and smoothed particle laws and proves uniqueness in the weak density class. For each finite $T$, one exponent $1<p<2$ works for all particle counts and all radii $0<h\le1$ with $Nh^2\le1$. [AllPowers.power_bound](../FengWangKac/SharpTailSupremum.lean) bounds the two supremum moments of the density ratios and the integrated power dissipation of the smoothed system for $h=N^{-1/2-\eta}$, uniformly over $\eta\ge0$. See [GlobalPowerEstimate](../FengWangKac/SharpTailCommon.lean) for the precise costs and [SharpTailOriginal](../FengWangKac/SharpTailOriginal.lean) for the original data class.

Write $\rho_t$ for the velocity convolution of $f_t$ at scale $h$. The [positive-time estimates](../FengWangKac/SharpPositiveReference.lean) and the [initial trace](../FengWangKac/SharpAveragedTrace.lean) give [smoothing_of_sobolev](../FengWangKac/SharpSobolevSmoothing.lean). Both $\rho_t/f_t-1$ in $L^r(f_t)$ and $f_t/\rho_t-1$ in $L^r(\rho_t)$ are $O_r(h^2)$ for $1\le r<\infty$, including at zero. The differential identities hold for positive times.

Let $F_1$ and $P_1$ denote the first marginals at time $t$ for the original and smoothed initial products, respectively. For $Nh^2\le1$, [transfer_of_sobolev](../FengWangKac/SharpSobolevTransfer.lean) gives the [two comparisons](../FengWangKac/SharpSmoothTransferEstimate.lean) uniformly on $[0,T]$,

$$
\int\frac{(F_1-P_1)^2}{P_1+\rho_t}\,dv\le Ah^4,\qquad
H(F_1\mid f_t)\le100H(P_1\mid\rho_t)+Bh^4(1+\log N)+C/N^3.
$$

[SharpSmoothLocalRates](../FengWangKac/SharpSmoothLocalRates.lean) combines this estimate with the static reduction, the smoothing comparison and Pinsker's inequality. Its input [SmoothFirstBound](../FengWangKac/SharpSmoothLocalFirst.lean) asks for $D_1(P_t\mid\rho_t)\le D/N^2$ at $h=N^{-1/2-\eta}$ for all sufficiently large $N$. Here $P$ starts from the product of the smoothed initial profile and $\rho_t$ is the smoothing of $f_t$. The constants and the large-particle threshold must be uniform in the solutions. The proof handles the smaller counts separately.

## Regularity and particle geometry

[SharpCommonRegular](../FengWangKac/SharpCommonRegular.lean) constructs a spatially smooth representative $g$ of the smoothed system's first marginal, with continuity of every spatial derivative up to time zero. Set $s=g+\rho$ and $\phi=\nabla\log s-\nabla\log\rho$. The results [smder and smder_score](../FengWangKac/SharpCommonRegularity.lean) control the Gaussian moment of $s$ and, for each coordinate and ordered derivative $I$, the $L^r(s)$ norm of $h^{|I|+1}\partial_I\phi_i$ for every fixed $r\ge1$. The bounds are uniform when $Nh^2\le1$.

[smder_of_sobolev](../FengWangKac/SharpSobolevCommon.lean) gives the same estimates from weak initial logarithmic derivatives. One representative works on $[0,T]$ for every finite $r\ge1$ and every ordered derivative. For $j=|I|\ge1$,

$$
\|\partial_I\log s\|_{L^r(s)}+\|\partial_I\log\rho\|_{L^r(s)}
\le C_{I,r}h^{-j}.
$$

At fixed $h$, [differentiating the convolution kernel](../FengWangKac/SharpCommonTrace.lean) gives a right limit for each spatial derivative. The [normalized derivatives of the product](../FengWangKac/SharpCommonTraceProduct.lean) inherit this limit. [Fatou's lemma](../FengWangKac/SharpCommonTraceMoment.lean) passes their uniform moments to time zero before [contraction along the particle evolution](../FengWangKac/SharpCommonTraceRegular.lean). This avoids evaluating a weak Hessian at individual initial velocities.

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

## Centered pair terms

Let $S_i=\nabla_i\log(P/\rho^{\otimes N})$ in the weak sense and let $\mu$ be the one-particle law with density $\rho$. For the Coulomb matrix $a$, define

$$
T_\phi(v,w)=a(v-w)(\phi(v)-\phi(w)),\qquad
C_i=\frac1{N-1}\sum_{j\ne i}T_\phi(v_i,v_j)-\int T_\phi(v_i,w)\,d\mu(w).
$$

Write $b(v,w)=\phi(v)\cdot T_{\nabla\log\rho}(v,w)$. Subtract the mean of $b$ in its second argument, then subtract the mean of the result in its first argument. Denote the resulting function by $b^\circ$. The theorem [Frame.centered_rate](../FengWangKac/SharpDualRate.lean) proves integrability and the estimate

$$
\left|\mathbb E_P\left[\sum_i S_i\cdot C_i+
\frac1{N-1}\sum_{i\ne j} b^\circ(v_i,v_j)\right]\right|
\le C(1+\sqrt{\mathcal D_p})\sqrt D.
$$

The prefactor $C$ depends only on the reference bounds, the power bound and the chosen integer moment order. The first-marginal equation divides this sum by $N$ and includes the time scaling factor $(N-1)/N$.

* [Frame](../FengWangKac/SharpDualFrame.lean) specifies the score, density and power assumptions. For $1<p\le2$, the integer $r$ satisfies $1/r\le p-1$ and the sample size satisfies $\lfloor N/3\rfloor\ge8(8r+4)$.
* [Observable](../FengWangKac/SharpDualInput.lean) requires $\int s\,|\phi|_{\mathbb L}^2\le D$. [DifferenceBound](../FengWangKac/SharpDualPrimary.lean) uses a nonnegative measurable function $W$ with $|\phi(v)-\phi(w)|\le |v-w|(W(v)+W(w))$ and $N^{-1-1/(2r)}\int s W^2\le D$. The test is a smooth gradient. The additional finite moments used to justify integration by parts need no uniform bound.
* [Frame.primary_rate](../FengWangKac/SharpDualPrimaryRate.lean) treats the score pairing with $C$. Two complementary groups cancel the affine modes. [SharpDualVectorIBP](../FengWangKac/SharpDualVectorIBP.lean) tests the score in one group with coefficients depending measurably on the other.
* [Frame.secondary_rate](../FengWangKac/SharpDualSecondary.lean) handles the doubly centered scalar remainder. [Frame.tertiary_rate](../FengWangKac/SharpDualTertiary.lean) handles the skew score term. Averaging over both groups and using [the ordered-pair identity](../FengWangKac/SharpDualPairs.lean) avoids choosing a pointwise equivariant version of the score.
* [Skew.centered_bound](../FengWangKac/SharpSkewCancellation.lean) combines the last two estimates. The contraction with the skew matrix has zero integral under both the reference law and the joint particle density.

## The one-velocity terms and the rate

[SharpBalanceShift](../FengWangKac/SharpBalanceShift.lean) identifies the marginal score against every measurable $Y$ with $\int |Y|^2g<\infty$,

$$
\mathbb E_P[S_i\cdot Y(v_i)]=\int s\,\phi\cdot Y.
$$

The proof uses $\nabla g-g\nabla\log\rho=s\phi$, which also holds at zeros of $g$. [SharpBalanceIdentity](../FengWangKac/SharpBalanceIdentity.lean) combines the ordered pair sums with the reference flux. The mean drift enters with coefficient $1/N$. The other one-velocity term from centering the scalar kernel is a [column of zero reference mean](../FengWangKac/SharpBalanceColumn.lean). Its expected value is controlled by testing $g-\rho$ against a polynomially growing function.

Write $Z^2=\int s|\phi|_{\mathbb L}^2$. The [mean response](../FengWangKac/SharpCrossResponse.lean) equals the Landau quadratic form integrated against $s$ minus

$$
\iint \rho(v)s(w)\,\phi(v)\cdot a(v-w)\phi(w)\,dv\,dw .
$$

[SharpCrossPropagation](../FengWangKac/SharpCrossPropagation.lean) obtains a Hardy bound for $s$ independent of $N$. With the Gaussian moment it controls the [near part](../FengWangKac/SharpCrossNearIntegral.lean) by $C\sqrt d\, Z^2$ for a cutoff radius $d$. For the [far part](../FengWangKac/SharpCrossFarIntegral.lean), integration by parts gives $C_d\sqrt{\mathcal H}\, Z$. The radial cutoff derivative vanishes after contraction with the Coulomb tensor. [SharpCrossCoercive](../FengWangKac/SharpCrossCoercive.lean) absorbs the near part using the anisotropic lower bound on the Landau quadratic form.

[SharpBalanceRate](../FengWangKac/SharpBalanceRate.lean) proves the instantaneous estimate

$$
\mathrm{smoothedRate}\le -c Z^2+B\sqrt{\mathcal H}\,Z+
\frac B N(1+\sqrt{\mathcal D_p})(Z+N^{-2}).
$$

[SharpBalanceSnapshot](../FengWangKac/SharpBalanceSnapshot.lean) verifies the score, moment, tail and Hardy inputs at almost every time along the same weak solution used in the integrated chain rule. [Balance.smooth_rate](../FengWangKac/SharpBalanceTrajectory.lean) then proves the smoothed $D_1$ bound conditional on a uniform two-point estimate for the smoothed samples.

## The short distance estimate

[Balance.differences](../FengWangKac/SharpDifferences.lean) proves that for $h=N^{-1/2-\eta}$ there is a nonnegative measurable $W$ such that

$$
|\phi(v)-\phi(w)|\le |v-w|(W(v)+W(w)),\qquad
N^{-1-1/(2r)}\int W^2s\le K^2(Z+N^{-2})^2.
$$

The proof works with one local integral on a ball. Its radius is fixed independently of the center.

1. Set $X=N^{\eta/4}$ and $R=h/X^4$. Choose a positive integer $q$ large enough that $N^6X^4\le X^q$. The [fourth moment estimate](../FengWangKac/SharpDifferenceLocal.lean) applied to powers of scaled derivatives times $s^{1/4}$ gives [pointwise bounds](../FengWangKac/SharpDifferenceControl.lean) with weight $a=s^{1/(4q)}$. In particular $a$ has Lipschitz constant at most $CX/h$.
2. If $Xa(v)\ge1$, [density comparison](../FengWangKac/SharpDifferenceGood.lean) gives $a(v)\le 2a(z)$ throughout the ball of radius $R$. The order $q$ derivatives there, multiplied by $R^q$, are bounded by $2C/N^2$. [Local interpolation](../FengWangKac/SharpDifferenceInterpolation.lean) subtracts a smooth average at each derivative order. The next derivative bounds its oscillation, while integration by parts puts the derivatives of the average on the kernel. Cauchy–Schwarz and [translation invariance](../FengWangKac/SharpDifferenceMeanIntegral.lean) then bound the square integral.
3. For [two low density endpoints](../FengWangKac/SharpDifferenceSparse.lean), the bound uses $18C^2N^{-2}s^{-1/4}$. Its weighted square integrates by [the Gaussian tail](../FengWangKac/SharpDifferenceThinEnergy.lean). At distance at least $R$, the term $|\phi|/R$ suffices.
4. The [combined majorant](../FengWangKac/SharpDifferenceMajorant.lean) works for every pair. The [metric comparison](../FengWangKac/SharpDifferenceMetric.lean) uses a velocity moment and the scaled fourth moment of the score at large velocities. The [power calculation](../FengWangKac/SharpDifferenceBudget.lean) absorbs the loss $(R^{-1}X^4)^2$ into the short distance factor.

[SharpSmoothedRate](../FengWangKac/SharpSmoothedRate.lean) takes $r=\lceil (p-1)^{-1}\rceil$ and $\eta=(p-1)/200$. The resulting estimate for the smoothed first marginal feeds into [local_rates_of_reference](../FengWangKac/SharpLocalUpper.lean), which handles the change of initial law, every smaller particle count, and all marginal orders.

## Matching lower bounds

For a centered Gaussian of energy three with non-scalar covariance and any $T>0$, [sharp_local_lower](../FengWangKac/SharpLocalLower.lean) produces $t_*\in(0,T]$, $b>0$ and a particle threshold. For every $N$ beyond that threshold, every weak solution with the product initial law and **all** $1\le k\le N$, [Matching](../FengWangKac/SharpLowerMatching.lean) gives

$$
\lVert F_{N,k}(t_*)-f_{t_*}^{\otimes k}\rVert_1\ge b\,k/N,\qquad
D_k(t_*)\ge \tfrac12 b^2(k/N)^2.
$$

[optimal_local_rates](../FengWangKac/SharpOptimalLocal.lean) combines these estimates with the upper bounds on the whole interval and weak particle existence and uniqueness. The version [optimal_local_rates_of_continuity](../FengWangKac/SharpOptimalLocal.lean) uses the same continuum assumptions as the continuity formulation of the original theorem. Write $q(v)=\langle Av,v\rangle$ with $A$ equal to minus half the [precision operator](../FengWangKac/SharpPrecision.lean). [Anisotropic.initial](../FengWangKac/SharpLowerGaussian.lean) derives the initial bounds from the Gaussian shape, strict negative definiteness, symmetry, non-isotropy, mass and energy.

### A quadratic test for the first marginal

Let $m(t)=\int q f_t$ and $m_N(t)=\int q F_{N,1}(t)$. The proof uses the same unbounded quadratic test for the first marginal and for larger blocks.

1. The [weak generator](../FengWangKac/SharpLowerGenerator.lean) gives a symmetrized pair kernel $B_q$ with a [Coulomb bound](../FengWangKac/SharpLowerWeakKernel.lean). [Energy cutoffs](../FengWangKac/SharpLowerExhaust.lean) justify testing the weak equation. The [particle increment](../FengWangKac/SharpLowerKacMoment.lean) has coefficient $(N-1)/N$. The [continuum increment](../FengWangKac/SharpLowerIncrement.lean) follows by taking the large-particle limit.
2. For each $\varepsilon>0$, [Control.short_time](../FengWangKac/SharpLowerShortTime.lean) proves that for every sufficiently large $N$ and all sufficiently small $t\ge 0$,
   $$
   |N(m_N(t)-m(t))+m(t)-m(0)|\le\varepsilon t.
   $$
   The thresholds are independent of each other. A [two-label Hardy inequality](../FengWangKac/SharpLowerHardy.lean), [likelihood comparison](../FengWangKac/SharpLowerLikelihood.lean) and the two-particle entropy bound control the singular part of the kernel. For the bounded part, [centering](../FengWangKac/SharpLowerCentered.lean) and the [initial entropy estimate](../FengWangKac/SharpWeakEntropy.lean) control the term with zero mean in each variable. Smooth tests of one velocity handle the remaining terms.
3. At time zero $q$ differs from the log density by a constant. [Integration by parts](../FengWangKac/SharpLowerCancellation.lean) and the [strict sign identity](../FengWangKac/SharpLowerSign.lean) give
   $$
   2\iint B_q(v,w) f_0(v)f_0(w)\,dv\,dw
   =-\iint |v-w|\,|a(v-w)(\nabla q(v)-\nabla q(w))|^2 f_0(v)f_0(w)\,dv\,dw<0.
   $$
   A [non-scalar form](../FengWangKac/SharpLowerQuadratic.lean) has a nonzero tangential gradient on an open set. [Separation](../FengWangKac/SharpLowerSeparation.lean) now gives one positive time with $m(t_*)\ne m(0)$ and $|m_N(t_*)-m(t_*)|\ge a_*/N$ for a fixed $a_*>0$.

### From two labels to every block

For $k\ge 2$, use $q(\sum_{i=1}^k v_i)/k-q(v_1)$. By [exchangeability](../FengWangKac/SharpLowerBlockMean.lean) and [conservation of the total momentum law](../FengWangKac/SharpLowerConservation.lean), its expectation differs from the product expectation by $(k-1)(m(0)-m_N(t_*))/(N-1)$. The [diagonal estimate](../FengWangKac/SharpLowerDiagonal.lean) gives $m_N(t_*)\to m(t_*)$. For $k=1$, the test is $q(v_1)$ itself. A [fourth moment bound](../FengWangKac/SharpLowerBlock.lean) and [two applications of Cauchy–Schwarz](../FengWangKac/SharpLowerTest.lean) convert the expectation gaps and entropy upper bounds into the stated distance lower bound. Pinsker's inequality then gives the entropy lower bound.

## Why a global square bound can fail

[sharpness_and_growth](../FengWangKac/SharpSquareContrast.lean) uses a single [Gaussian datum](../FengWangKac/SharpSquareExample.lean) with variances $5/2,1/4,1/4$. It satisfies the sharp local entropy estimates. Yet there are $B>1$ and $T_0>0$ such that for all $t\ge T_0$ and all $N\ge1$,

$$
\int \frac{F_N(t)^2}{f_t^{\otimes N}}\,dV\ge B^N,\qquad
\chi^2(F_N(t)\mid f_t^{\otimes N})\ge B^N-1.
$$

The [second moment](../FengWangKac/SharpSquareMoment.lean) and [chi-squared divergence](../FengWangKac/SharpSquareDivergence.lean) take values in the extended nonnegative reals. Neither inequality assumes finiteness. [Failure](../FengWangKac/SharpSquareFailure.lean) states that at every such fixed time, both quantities exceed any prescribed constant for all sufficiently large particle counts.

The [growth theorem](../FengWangKac/SharpSquareGrowth.lean) only requires the original initial assumptions and $\int \langle e,v\rangle^2 f_0(v)\,dv>2$ in some unit direction $e$. Put $m_t(x)=\int\exp(\langle x,v\rangle)f_t(v)\,dv$. By [conservation and Cauchy–Schwarz](../FengWangKac/SharpSquareTilt.lean), the second moment is bounded below by $(m_0(x)^2/m_t(2x))^N$. The [two-sided exponential estimate](../FengWangKac/SharpSquareVariance.lean) applied to $x=\pm z e$ gives a choice with $m_0(x)>\exp(|x|^2)$. By [relaxation](../FengWangKac/SharpSquareRelaxation.lean) and uniform Gaussian bounds, $m_t(2x)\to \exp(2|x|^2)$. This proves a uniform gap above one for the base of the power, without differentiating the moment generating function.
