# Kac's particle approximation

A Lean 4 formalization of work by Xuanrui Feng and Zhenfu Wang. The first paper is
[*Quantitative Kac's particle approximation for the Landau equation with Coulomb interactions*](https://arxiv.org/abs/2612.05077v1).
Section and result numbers for the original paper refer to arXiv v1.

The English discussion draft [*Sharp propagation of chaos from Kac's diffusion to the Coulomb Landau equation*](paper/Kac-Landau.pdf) brings the original results, the improved full entropy estimate, the optimal marginal rates and the matching lower bounds together in one article. The [single-file LaTeX source](paper/Kac-Landau.tex) builds independently. The [proof index](paper/README.md) links the arguments to the corresponding Lean statements and explains where the proofs differ. The [mathematical review](paper/ProofReview.md) records corrections by source line and links to the [supplementary Lean proofs](paper/ReviewChecks.lean).

[Landau results](#landau-results) · [Qualifications](#qualifications-to-the-original-text) · [Open Boltzmann results](#boltzmann-results-still-open-in-lean) · [Build and verify](#build-and-verify)

## Landau results

**Original paper.** [`original_from_initial`](FengWangKac/OriginalFromInitial.lean) proves Theorems 1.3 and 1.5, Corollary 1.4 and Proposition 1.6 starting from [Assumption 1.2](FengWangKac/Initial.lean). It constructs the global Landau solution and the weak particle solution for each positive particle count and proves uniqueness in the classes below. The [proof guide](docs/ProofGuide.md) maps Sections 1–6 to Lean declarations.

**Conservative stochastic particle system.** [`sde_from_initial`](FengWangKac/KacStochasticSolution.lean) constructs independent Brownian motions for the unordered pairs, continuous particle trajectories with independent initial velocities, and the antisymmetric Itô equation of Section 1.2. The [Markov process](docs/ParticlePaths.md) conserves total momentum and energy simultaneously at all times. The [construction](docs/StochasticIntegrals.md) identifies its one-time densities with the unique weak solution of the master equation. [`stochastic_rates_from_initial`](FengWangKac/KacStochasticRates.lean) gives the original and improved rates for this same process on all horizons.

**Construction of the reference flow.** [Landau.global_solution](FengWangKac/LandauGlobalSolution.lean) constructs the solution on the entire nonnegative time axis. The [proof](docs/Landau.md) passes through a regularized equation, positive-time smoothing, a one-sided Hessian trace and a [threshold argument](docs/Landau.md#from-the-stopping-time-to-the-full-half-line) based on Fisher monotonicity.

**Improved finite-time result.** Let $H_N$ denote relative entropy per particle. [`inverse_from_initial`](FengWangKac/SharpInverseFromInitial.lean) proves $\sup_{0\le t\le T} H_N(t)\le A e^{CT}/N$ for the same solution class, with $A,C$ independent of $N$ and $T$. The [proof](docs/InverseParticle.md) controls the radial component of the flux separately and avoids a logarithmic loss.

**Optimal local bounds in the sense of Lacker.** [rates_from_initial](FengWangKac/SharpLocalFromInitial.lean) gives both the full and local rates for the constructed flow. [`local_rate_of_sobolev`](FengWangKac/SharpSobolevRate.lean) proves the finite-time bounds $D_k\le K_T(k/N)^2$ and $d_{N,k}\le\sqrt{2K_T}\,k/N$ for weak initial logarithmic derivatives. [rates_from_law](FengWangKac/SharpSobolevFullRate.lean) constructs both solutions for almost everywhere initial data, proves uniqueness, and gives the full $1/N$ and local estimates for all finite horizons with the same trajectories. The constant depends only on $L_0,L_1,L_2,T$. Here $D_k$ is the total relative entropy of the first $k$ particles and $d_{N,k}$ is their $L^1$ distance from the product law.

[stochastic_rates_from_law](FengWangKac/SharpStochasticRates.lean) realizes the original and smoothed particle laws by weak solutions of the stochastic equation. Uniqueness here concerns the one-time densities.

The [local entropy guide](docs/SharpLocal.md) covers the [smoothing and comparison estimates](docs/SharpLocal.md#evolution-and-smoothing) and the [derivative estimates through time zero](FengWangKac/SharpSobolevCommon.lean).

**Optimality.** For every centered non-isotropic Gaussian of energy three and $T>0$, [optimal_from_initial](FengWangKac/SharpOptimalFromInitial.lean) gives matching lower bounds $d_{N,k}(t_*)\ge b\,k/N$ and $D_k(t_*)\ge (b^2/2)(k/N)^2$. The same $t_*\in(0,T]$ and $b>0$ work for all sufficiently large $N$ and all $1\le k\le N$. The [proof](docs/SharpLocal.md#matching-lower-bounds) treats the first marginal by a short-time expansion and larger blocks by conservation of total momentum.

**Global second moment.** The [same Gaussian example](FengWangKac/SharpSquareContrast.lean) satisfies the optimal entropy bounds and has exponentially growing full likelihood second moment in $N$ at every sufficiently late fixed time. The [variance criterion](docs/SharpLocal.md#why-a-global-square-bound-can-fail) also applies to non-Gaussian data.

**Uniform bound from the improved rate.** [Sharp.uniform_from_initial](FengWangKac/SharpUniformFromInitial.lean) combines the finite-time estimate with the two-time comparison at $s=(\log N)/(2C)$. For the original data, put $E_N=D\exp[-d(\log N)^{2/5}]$. The suprema over all $t\ge0$ of $H_N$, $D_k$ and $d_{N,k}$ are at most $E_N$, $kE_N$ and $\sqrt{2kE_N}$, respectively. This corollary uses the improved finite-time estimate. The [original estimates](#original-landau-estimates) below retain the exponents in arXiv v1.

### Qualifications to the original text

**Scope of Proposition 3.5.** The [extended inequality](FengWangKac/ExtendedDefect.lean) covers arbitrary low-energy probability densities at every nonnegative reference time. Its [finite case](FengWangKac/DefectAllTimes.lean) uses a distributional relative score. A [two-particle counterexample](FengWangKac/DefectObstructionDissipation.lean) at the paper's energy threshold has finite entropy and finite collision cost computed from the pointwise score, yet both signs of the defect have infinite integral. The [proof guide](docs/ProofGuide.md#the-domain-of-proposition-35) explains the distinction.

**Definition 5.7.** The [projection and its residual](FengWangKac/Projection.lean) are unique. When all particle velocities coincide, different affine coefficients give the same projection. [Coefficient uniqueness](docs/ProofGuide.md#a-qualification-to-definition-57) holds as soon as two velocities differ. Both qualifications are accounted for in the proofs of the main theorems.

## Boltzmann results still open in Lean

The remaining global existence question in the [Boltzmann manuscript](docs/Boltzmann.md) concerns very soft potentials. [Hard spheres](#maxwell-molecules-and-hard-spheres) now have a direct construction from the initial data.

### Global very soft potentials

Write $\sigma=-2-\gamma-\nu$ for $-3<\gamma\le-2$ and $0<\nu<2$. The remaining question is whether the initial and angular hypotheses of the manuscript guarantee **global classical regularity for arbitrary data throughout $\sigma>0$**. For a fixed angular law and initial class $C,a,L$, [ISV.uniform_crossing](FengWangKac/BoltzmannHSUkCorollary.lean) proves the global classical corollary and uniform entropic chaos for $\sigma\le\delta$ with some $\delta>0$. [ISV.near_equilibrium](FengWangKac/BoltzmannHSLlCorollary.lean) covers the full exponent range under a small relative entropy condition.

For $3/(3+\gamma+\nu)<p<3/(3+\gamma)$ in the strictly supercritical case, [ISV.near_weak](FengWangKac/BoltzmannThermalTailChaos.lean) gives global regularity and time-uniform entropic chaos with a small entropy threshold uniform under an initial weak $L^p$ bound and one velocity moment bound. The theorem requires [no common peak or Fisher bound](docs/BoltzmannContinuation.md#small-entropy-without-a-common-peak-or-fisher-bound). Without entropy smallness, the same family has a [common positive classical lifespan](FengWangKac/BoltzmannThermalTailLocal.lean).

The [common smoothing estimate](docs/BoltzmannContinuation.md#a-common-bound-at-positive-times) is $\|f_t\|_\infty\le\max\{M,(\alpha t/2)^{-1/\alpha}\}$ for $1-p(1+\gamma/3)<\alpha<p\nu/3$, with a sufficiently high initial moment. It holds on the common interval for general data and [for all positive times](FengWangKac/BoltzmannThermalCoolingGlobal.lean) in the small entropy class.

[ISV.weak_crossing](FengWangKac/BoltzmannWeakNeighborhoodCritical.lean) allows [simultaneous variation of the initial law and kinetic exponent](docs/BoltzmannContinuation.md#perturbing-the-initial-law-and-kinetic-exponent-together) near any admissible critical datum. A weak $L^p$ bound, a single velocity moment bound and sufficient $L^1$ proximity give a strictly supercritical strip with global regularity, uniform entropic chaos and $L^1$ stability for all times.

For fixed momentum and energy, [ISV.distribution_crossing](FengWangKac/BoltzmannUniformDataChaos.lean) gives a [common strictly supercritical strip](docs/BoltzmannContinuation.md#a-common-strip-without-initial-peak-or-fisher-bounds) under a Gaussian lower bound, a weak $L^p$ bound with $3<p<3/(1-\nu)$, and two velocity moment bounds. It gives global regularity, instantaneous smoothing and time-uniform entropic chaos, with no proximity condition or common initial Fisher or peak bound.

In the entire range $\sigma\ge0$, [Terminal.alternative](FengWangKac/BoltzmannTerminalAlternative.lean) constructs a global conservative weak solution with Fisher control and relaxation. It proves uniform entropic chaos up to and including the first possible loss of regularity, with the finite-time rates on every shorter interval. For $0<\sigma<\nu$, [partial regularity](FengWangKac/BoltzmannHSUrRegularity.lean) confines possible singular times to a compact null set of Hausdorff dimension at most $\sigma/\nu$.

In the same range $\sigma\ge0$, [Late.from_datum](FengWangKac/BoltzmannLargeTimeLimits.lean) proves **joint convergence as $N,t\to\infty$**. The relative entropy per particle with respect to both the equilibrium tensor and the evolving tensor tends to zero, and each fixed marginal converges in $L^1$. The [two thresholds](docs/BoltzmannContinuation.md#joint-limit-at-large-times) impose no relation between $N$ and $t$.

For **all $\sigma\ge0$**, [eventual regularity](docs/BoltzmannContinuation.md#eventual-regularity-for-all-supercritical-powers) holds for every viscosity limit. The exceptional times form a compact subset of $(0,\infty)$. The solution is [jointly smooth off this set](docs/BoltzmannContinuation.md#smooth-convergence-on-closed-sets-of-regular-times). The viscosity subsequence converges in $L^1$ uniformly over all times and in every weighted spatial order on closed sets of positive regular times. The density converges to its Maxwellian in [Schwartz space](FengWangKac/BoltzmannFullRangeLayers.lean), with all positive time derivatives tending to zero in the same topology. For $\sigma>0$ the [pair criterion for uniform entropic chaos](docs/BoltzmannContinuation.md#finite-intervals-for-the-pair-test) reduces to finitely many intervals covering the exceptional set. For $0<\sigma\le\nu$ the union can have arbitrarily small measure.

For $\sigma>0$ the [inverse peak](docs/BoltzmannContinuation.md#endpoint-peak-estimates-and-singular-intervals) $\|f_t\|_\infty^{-\sigma/(1-\sigma)}$ has uniformly bounded variation on unit intervals. For $0<\sigma<\nu$, the peak has a uniform time integral on those intervals at the exponent $(\nu-\sigma)/(1-\sigma)$, and the singular set $E$ satisfies $\mathcal H^{\sigma/\nu}(E)=0$.

The [discrete pair criterion](docs/BoltzmannContinuation.md#discrete-pair-tests) reduces uniform entropic chaos to fixed-time narrow pair tests on preselected finite sets near $E$ along an unbounded subsequence of scales. For $0<\sigma\le\nu$ all samples can be regular times and the number at scale $r$ can be $o(r^{-\sigma/\nu})$. Proving the tests for arbitrary data remains open.

For $\sigma>0$, [Type I growth is excluded](docs/BoltzmannContinuation.md#exclusion-of-type-i-growth). At every singular time $T$ the product $(T-s)\|u_s\|_\infty^{-2-\gamma}$ must tend to infinity as $s\uparrow T$. A single sequence of bounded products suffices for regularity. A [first loss of uniform entropic chaos](FengWangKac/BoltzmannLeftPeakGlobal.lean) would require this divergence even though pointwise entropy chaos holds up to and including $T$.

The [finite-exponent estimate](docs/BoltzmannContinuation.md#high-superlevel-sets-at-a-singular-time) proves $(T-s)^{(p-3)/A}\|u_s\|_{L^{p,\infty}}^p\to\infty$ for every $p>3/(3+\gamma)$ at each singular time, where $A=-2-\gamma$. It also gives an endpoint Lorentz tail bound. A [subsequence of distribution estimates](FengWangKac/BoltzmannHighTailGlobal.lean) suffices for global regularity and uniform entropic chaos. Verifying the bounds for general data remains open.

For $3/(3+\gamma+\nu)<p\le3/(3+\gamma)$, [angular escape](docs/BoltzmannContinuation.md#between-the-critical-trace-and-loss-exponents) gives a regular interval $[s,s+H^{-1}]$ whenever $\sup_{M\ge1}M^p|\{u_s>M\}|\le K H^q$ with $0<q<(p(3+\gamma+\nu)-3)/\nu$, for all sufficiently large $H$ uniformly in $s>0$. The [time distribution test](FengWangKac/BoltzmannBalanceTailGlobal.lean) again gives a criterion for global regularity and uniform chaos.

At $p_0=3/(3+\gamma)$, failure of regularity forces [an interval of endpoint concentration](docs/BoltzmannContinuation.md#the-unweighted-endpoint-in-time-and-density). For arbitrarily large $R$, the weak $L^{p_0}$ norm exceeds a fixed multiple of $R$ on an entire interval of length $c/R$ near the singular time. The [criterion for global regularity and chaos](FengWangKac/BoltzmannLossWindowGlobal.lean) only tests densities above $C R^{1/(-2-\gamma)}$, with arbitrary fixed $C>0$.

At intermediate $p$ the [mixed endpoint test](docs/BoltzmannContinuation.md#the-intermediate-mixed-endpoint) attains $q=(p(3+\gamma+\nu)-3)/\nu$ with a polynomial velocity weight and a smallness condition. The weight decreases to zero at $p_0$. The [global implication](FengWangKac/BoltzmannMixedWindowGlobal.lean) remains conditional.

In the **strictly supercritical range**, [a finite unweighted weak bound at the critical exponent](docs/BoltzmannContinuation.md#a-finite-unweighted-weak-bound-at-the-critical-exponent) on some open left neighborhood of $T$ is equivalent to regularity at $T$. Its size can be arbitrarily large. The [global and uniform chaos theorems](FengWangKac/BoltzmannCriticalBandGlobal.lean) use this criterion. Proving the bound for general data remains open.

At the **critical exponent** $P=3/(3+\gamma+\nu)$, a [uniform threshold for superlevel volumes](docs/BoltzmannContinuation.md#a-critical-distribution-threshold) characterizes regularity at every $T>0$. The test only involves times $T-M^{-a}<t<T$ at high density levels $M$, for $0<a<2P\nu/(3(P-1))$. The [global and particle conclusions](FengWangKac/BoltzmannCriticalTailGlobal.lean) are conditional on the test. Critical smallness for general data remains open.

The [critical time average](docs/BoltzmannContinuation.md#time-averages-at-the-critical-scale) uses windows of length $c M^{-e}$ with $e=P\nu/3$ and arbitrary $c>0$. For any $de>-2-\gamma$, one only needs the estimate for $R\le M<R^d$ along **some unbounded sequence** of $R$. Failure of uniform entropic chaos would [force excess concentration in every such range](FengWangKac/BoltzmannCriticalWindowGlobal.lean) at a common positive time.

[Pressure at a cap of critical mass](docs/BoltzmannContinuation.md#pressure-at-a-cap-of-critical-mass) gives a uniform bound on the truncated inverse moment wherever the rescaled cap mass stays above a fixed positive level after a positive delay. It assumes a finite uniform weak $L^{3/(3+\gamma+\nu)}$ bound, with no smallness condition on its size.

The [Dini estimate at singular times](docs/BoltzmannContinuation.md#an-integral-constraint-on-type-ii-concentration) strengthens this exclusion. Write $A=-2-\gamma$ and $H(t)=\max(1,\|u_t\|_\infty)$. At any singular $T$ and every $0\le s<T$, the integral of $\min(H(t)^A,2^{nA})$ over $(s,T)$ grows faster than $n^{2-A}$. An upper bound of order $n^{2-A}$ along any unbounded subsequence on one such interval at each $T>0$ [implies global regularity and uniform chaos](FengWangKac/BoltzmannPeakSeriesCriteria.lean).

For $0<\nu<1$ and $p=1+2/(1-\nu)>3$, [DensityGain.intervals](FengWangKac/BoltzmannDensityGainExponent.lean) proves a uniform bound on the strong $L^{p/(p-1)}_t L^p_v$ norm of every polynomially weighted viscosity limit over all unit time intervals. The [comparison of exponents](docs/BoltzmannContinuation.md#strong-mixed-density-estimates-beyond-the-cubic) explains the remaining gap to the strictly supercritical regularity test.

In the strictly supercritical range, a singular time would force a [positive fraction of high-density time windows](FengWangKac/BoltzmannFrequentWindowCommon.lean) on one sequence common to all mixed endpoint exponents. For positive $q$ this implies a [logarithmic lower bound on truncated time integrals](FengWangKac/BoltzmannTruncatedWindowLower.lean). The [window count and integral tests](docs/BoltzmannContinuation.md#frequency-of-high-density-windows) permit exceptional scales. Proving the required upper bounds for general data remains open.

For every $\sigma=-2-\gamma-\nu>0$, the reciprocal peak $\|f_t\|_\infty^{-\sigma/(1-\sigma)}$, extended by zero at singular times, is [locally absolutely continuous](FengWangKac/BoltzmannPeakAbsolutePower.lean) on $(0,\infty)$. A [comparison in terms of the limit density](docs/BoltzmannContinuation.md#a-comparison-in-terms-of-the-limit-density) charges only regular times. If $0<\sigma<\nu$, the integrated weighted potential of order $2+\nu$ on every interval of length $h$ ending at a singular time is at least $c h^{\sigma/\nu}$.

For each viscosity limit, the [collision equation in $L^1$](FengWangKac/BoltzmannHSUtStrong.lean), [exact entropy balance](FengWangKac/BoltzmannHSUuBalance.lean) and [time-independent Gaussian lower bound](FengWangKac/BoltzmannCompactChaosFloor.lean) hold globally. [All polynomial moments of Fisher information and of the cubed density](FengWangKac/BoltzmannUniformScoreLimit.lean) are bounded uniformly over the entire half-line, including possible singular times. [PairLimit.iff_weak_pair](FengWangKac/BoltzmannPairLimitReverse.lean) makes uniform entropic chaos and uniform $L^1$ convergence of fixed marginals equivalent to narrow convergence of the two-particle marginal to $f_t\otimes f_t$ for almost every $t>0$. Proving this narrow convergence for the remaining data is open. The [continuation guide](docs/BoltzmannContinuation.md#the-two-particle-criterion-for-all-times) gives the argument.

For $\nu<1$, [the single-time test](docs/BoltzmannContinuation.md#a-single-time-and-entropy-after-that-time) makes entropic chaos at any individual time equivalent to narrow convergence of the two-particle marginal at that time. For $\gamma+\nu\le-2$, convergence of the per-particle entropy is uniform over the entire set of such times. Starting at any such $s$, the [upper bounds on departure](docs/BoltzmannContinuation.md#quantitative-departure-from-a-factorized-time) at $t\ge s$ have order $(t-s)^{2/(-2-\gamma)}$ for each fixed marginal and every strictly smaller positive exponent for entropy, up to arbitrarily small errors uniform in $s,t$ as $N\to\infty$.

For $\nu<1$, [Transport.from_limit](FengWangKac/BoltzmannTransportChaos.lean) extracts a second weak trajectory from any failure of factorization of a limiting hierarchy. [Uniqueness for conservative solutions](docs/BoltzmannContinuation.md#a-sufficient-uniqueness-theorem-for-the-one-particle-equation) with time-integrable Fisher information and fourth moment would therefore imply uniform entropic chaos. [Conservation](FengWangKac/BoltzmannTransportConservation.lean) and [bounds for every polynomial moment](FengWangKac/BoltzmannTransportMoments.lean) are proved in this class under the initial hypotheses. The [entropy of each component and the initial trace](docs/BoltzmannContinuation.md#entropy-of-each-component-and-the-initial-trace) further restrict the required uniqueness class. The selected trajectory satisfies $D(g_t\mid f_0)\le K t^{(\gamma+4)/2}$ for almost every $t\in(0,T]$.

[Restarting at a rough slice](docs/BoltzmannContinuation.md#restarting-entropy-control-at-a-rough-slice) gives a one-sided local uniqueness criterion after positive times. For $-3<\gamma<-2$ and $\nu<\min(1,2(\gamma+3))$, [the remaining uniqueness test](FengWangKac/BoltzmannRenewalSingular.lean) applies only at singular times where the one-sided weak peak condition fails.

For **all $\sigma=-2-\gamma-\nu>0$**, [a one-sided weak integral test](docs/BoltzmannContinuation.md#a-one-sided-criterion-for-singular-times) now characterizes global classical solvability with the quantitative conclusions. Equivalently, $(t-s)\|u_t\|_\infty^{-2-\gamma}$ tends essentially to zero from the right at every $s\ge0$. For $0<\sigma<\nu$ the test detects [each singular time individually](FengWangKac/BoltzmannRightPeakLocal.lean). Under $\gamma^2\le4\Lambda$, [finiteness of the weak norm alone](docs/BoltzmannContinuation.md#a-finite-weak-norm-for-the-full-spherical-range) on a right interval at each positive time suffices. The bound may depend on the starting time. An [equivalent concentration test](docs/BoltzmannContinuation.md#averaging-over-scales-of-concentration) uses only the duration of high local mass, averaged over scales. It also suffices to bound [truncated time integrals](docs/BoltzmannContinuation.md#logarithmic-growth-of-truncated-height-integrals) of the critical power by a constant times the logarithm of the truncation level for large levels. Obtaining such control for arbitrary admissible data remains open.

For $\sigma\ge0$ and **every** positive time, [boundedness on that slice alone](docs/BoltzmannContinuation.md#detecting-every-singular-time-from-one-slice) is equivalent to a common essential bound in a two-sided neighborhood. A [superlevel iteration](FengWangKac/BoltzmannIntegralLossSmoothing.lean) gives the same characterization by a [left time integral of the collision potential](docs/BoltzmannContinuation.md#left-integral-of-the-collision-potential). Whether every slice has this bound remains open for general supercritical data.

[CappedLoss.from_datum](FengWangKac/BoltzmannCappedLossAlternative.lean) joins the particle conclusions and the singular time estimates for one global weak solution. The [maximal ball mass criterion](docs/BoltzmannContinuation.md#counting-singular-times-by-maximal-ball-masses) gives an explicit threshold for each singular time. A finite lower limit of the time-integrated scale averages implies a [finite bound on the number of singular times](FengWangKac/BoltzmannCappedLossCounting.lean) in the interval. A [time-integrable Morrey bound](FengWangKac/BoltzmannCappedLossMorrey.lean) at the kinetic exponent on left neighborhoods of every positive time suffices for global classical continuation and uniform entropic chaos.

For every $\sigma>0$, [the physical weak gradient](docs/BoltzmannContinuation.md#a-bound-using-the-physical-weak-gradient) gives an additional uniform bound on departure from any chaotic time, for [marginals](FengWangKac/BoltzmannGradientChaosMarginal.lean) and [relative entropy](FengWangKac/BoltzmannGradientChaosEntropy.lean). A failure of uniform chaos would force at least logarithmic growth of a truncated gradient potential on every right interval from a singular time.

The [weighted logarithmic gradient estimate](docs/BoltzmannContinuation.md#a-weighted-moment-of-the-logarithmic-gradient) gives $\int_s^t\int\langle v\rangle^k u\,|\nabla\log u|^{2+\nu}\le C_k(1+t-s)$ for every nonnegative integer $k$ and $0<\nu\le1$. It holds across possible singular times and passes to the weak gradient of the physical solution.

For $0<\nu<1$ the [strong Sobolev endpoint](docs/BoltzmannContinuation.md#the-sobolev-endpoint-for-the-physical-density) gives $\int_s^t\|\langle v\rangle^k u_\tau\|_{L^{3/(1-\nu)}}\,d\tau\le C_k(1+t-s)$ for every nonnegative integer $k$.

[Fisher creation at the diffusion rate](docs/BoltzmannContinuation.md#fisher-creation-at-the-diffusion-rate) gives $I_j(f_t)\le C_j t^{-2/\nu}$ for every polynomial weight on smooth intervals of length at most one. [RapidFisher.initial_rate](FengWangKac/BoltzmannRapidFisherInitial.lean) uses an initial Gaussian lower bound, one initial velocity moment and a cubic integral bound throughout the interval. The constant is independent of the initial Fisher information.

[WindowMass.criterion](FengWangKac/BoltzmannWindowMassGlobal.lean) characterizes regularity at a positive time $T$ by [small weighted masses of velocity balls](docs/BoltzmannContinuation.md#critical-ball-masses-on-the-angular-time-scale) of radius $r$ in windows $T-Hr^\nu<t<T$, for any fixed $H>0$. A failure of uniform entropy chaos forces violations for arbitrarily small radii at a time through which entropy chaos holds.

The [integrated version](docs/BoltzmannContinuation.md#summability-on-nested-time-intervals) gives a dichotomy for dyadic radii. At a regular time the integrated weighted ball costs are summable. At any singular time every sufficiently long partial sum exceeds a fixed positive multiple of the number of scales. [Accumulated.failure](FengWangKac/BoltzmannAccumulatedGlobal.lean) gives the same obstruction at a possible loss of uniform entropic chaos.

The [summed endpoint estimate and logarithmic covers](docs/BoltzmannContinuation.md#logarithmic-covers-of-the-singular-times) hold for every viscosity limit in the strictly supercritical range. At exponent $\sigma/\nu\le1$, [finite interval covers](FengWangKac/BoltzmannTimeContentLogarithmic.lean) of the possible singular times have arbitrarily small cost even with an extra logarithmic factor.

[Comparison after a positive delay](docs/BoltzmannContinuation.md#comparison-after-a-positive-delay) gives a logarithmic obstruction to a first loss of uniform entropic chaos even with a neighborhood of the starting time omitted. The [summed gradient bound](docs/BoltzmannContinuation.md#summing-the-truncated-gradient-potentials) applies on arbitrary intervals with the factor $r^\sigma$ at scale $r$.

With [a cutoff varying with elapsed time](docs/BoltzmannContinuation.md#a-cutoff-that-varies-with-elapsed-time), the accumulated comparison error is [a convergent series](FengWangKac/BoltzmannDelayedExact.lean) for **every fixed multiplier**. [Delayed.total_chaos](FengWangKac/BoltzmannDelayedTotal.lean) would give uniform entropic chaos if its infimum over multipliers vanished at each possible first loss. This remains open for general strictly supercritical data. [Delayed.threshold_chaos](FengWangKac/BoltzmannDelayedThreshold.lean) gives an alternative test involving a finite sum for each multiplier.

[Weighted bounds on inverse powers of distance](docs/BoltzmannContinuation.md#weighted-inverse-powers-of-distance) hold for the density and the Fisher integrand. The [weighted endpoint estimate](docs/BoltzmannContinuation.md#the-weighted-endpoint) reaches orders $2+\nu$ and $\nu$ with a [single time bound](FengWangKac/BoltzmannUniformScoreJoint.lean) for all velocity centers whose integrals over unit intervals are uniformly bounded. For $0<\sigma\le\nu$, [WeightedEndpoint.from_datum](FengWangKac/BoltzmannWeightedEndpointAlternative.lean) gives a closed null set of times of failure of local essential boundedness, including the case $\gamma+2\nu=-2$. On that line the [pointwise collision equation](FengWangKac/BoltzmannEndpointStripGlobal.lean) holds at **every velocity** off this one exceptional set. Uniform entropic chaos for this solution holds through its first possible singular time.

For every $0<\nu<1$, the [global velocity Hölder estimate](docs/BoltzmannContinuation.md#velocity-regularity-on-bounded-strips) holds for some $\nu<\alpha<1$ after any positive delay on time strips with a common essential density bound. On [every compact interval of positive regular times](FengWangKac/BoltzmannSpatialPointInterval.lean), the physical collision integral converges absolutely at every velocity, equals the two-sided time derivative and is Hölder continuous in space and time. The estimates also give [uniform entropy and marginal convergence](docs/BoltzmannContinuation.md#uniform-chaos-starting-at-a-positive-time) on $[s,t]$ from entropy chaos at $s>0$ and local essential boundedness of the reference on $[s,t)$. The right endpoint may be singular. The [two-particle criterion](FengWangKac/BoltzmannWindowWeak.lean) only needs weak pair convergence at almost every intermediate time and entropy chaos at $s$.

A [right-sided integral test](docs/BoltzmannContinuation.md#one-sided-integrals-of-density-potentials) uses the density alone. For $0<\sigma<\nu$, each singular time forces [two-sided divergence of the approximating center dissipations](FengWangKac/BoltzmannRightCostEscape.lean), uniformly in a neighborhood on a tail of the chosen subsequence.

The [unweighted single-time criteria](docs/BoltzmannContinuation.md#unweighted-criteria-on-a-single-time-slice) include $L^{p_c,q}$ for a fixed $q>1$ and a pressure test allowing a positive power of $\log(1/r)$ along any sequence of radii approaching zero. The [global implications](FengWangKac/BoltzmannTraceLocalLogGlobal.lean) allow the sequence to vary with the time.

On the full range $\sigma\ge0$, [CapMass.slice_iff](FengWangKac/BoltzmannCapMassCriterion.lean) makes global classical solvability with the quantitative conclusions equivalent to essential boundedness of the chosen viscosity limit **at every positive time**, allowing arbitrary dependence of the bound on time. At a [first singular time](FengWangKac/BoltzmannCapMassAlternative.lean) every small-ball mass estimate with exponent $m>-\gamma-\nu$ must fail. The [single-time criteria and proof](docs/BoltzmannContinuation.md#a-criterion-on-each-time-slice-for-the-full-range) include a criterion using [one weighted inverse moment](docs/BoltzmannContinuation.md#a-single-weighted-inverse-moment) with a fixed exponent. The [quantitative trace criterion](docs/BoltzmannContinuation.md#a-quantitative-critical-trace) allows divergent inverse moments and gives a dyadic summability test with exponent strictly above one. An [equivalent weighted Lorentz test](docs/BoltzmannContinuation.md#a-critical-lorentz-test) at $p_c=3/(3+\gamma+\nu)$ uses distribution thresholds on each individual slice. The [localized estimate](FengWangKac/BoltzmannFocusBalls.lean) and [dichotomy](FengWangKac/BoltzmannFocusDichotomy.lean) separate concentration on bounded velocity sets from concentration at centers escaping to infinity.

Global classical continuation would also yield the quantitative rates on every finite interval. [Viscosity.global_criterion](FengWangKac/BoltzmannHSLpCriterion.lean) gives an equivalent condition for classical continuation in terms of the time integral of $\|f_t\|_\infty^{-2-\gamma}$. [Relaxation.corollary](FengWangKac/BoltzmannRelaxationUniform.lean) derives the particle results from the stronger input [ISV.Existence](FengWangKac/BoltzmannISVExistence.lean).

[Critical.rates](FengWangKac/BoltzmannCriticalPeaks.lean) gives the particle conclusions in the integrated class under a [weighted tail criterion](docs/Boltzmann.md#continuation-at-the-critical-lebesgue-exponent) at $p_c=3/(3+\gamma+\nu)$. An unweighted $L^p$ bound for some $p>p_c$ on each finite horizon also [suffices](FengWangKac/BoltzmannCriticalStrict.lean). Both conditions concern local solutions up to their stopping times. Deriving either bound solely from the initial hypotheses remains open here.

[Morrey.rates](FengWangKac/BoltzmannMorreyCriterion.lean) gives a [local mass alternative](docs/Boltzmann.md#a-critical-local-mass-criterion). It suffices to exclude concentration on small balls centered at high maxima with large relative growth, with a fixed smallness threshold at dimension $-(\gamma+\nu)$. This criterion still requires an a priori estimate.

[Hessian.rates](FengWangKac/BoltzmannHessianRates.lean) reduces global classical existence and chaos in the same open range to a [static bound for the production of a curvature integral](docs/Boltzmann.md#reduction-to-curvature-production-for-a-single-density). This inequality is a new sufficient condition. Its sign and validity remain to be established.

In the same very soft potential class with $\gamma+\nu\ge-2$, [Continuation.through_critical](FengWangKac/BoltzmannCriticalTheorem.lean) constructs a global solution in the time-integrated class under the angular power law and the sphere inequality with $\gamma^2\le4\Lambda$. The [subcritical argument](docs/Boltzmann.md#global-construction-in-the-subcritical-range) and the [critical argument](docs/Boltzmann.md#global-construction-on-the-critical-line) give the rates and uniform chaos directly. At $\gamma+\nu=-2$ the proof uses a weighted Fisher estimate and the integrated dissipation of the sum of the two scores. At $\gamma=-2$, [Curvature.endpoint](FengWangKac/BoltzmannCurvatureEndpoint.lean) supplies the [sphere inequality](docs/Boltzmann.md#a-universal-sphere-bound-in-three-dimensions). For the entire angular range $0<\nu<2$, [ISV.through_critical](FengWangKac/BoltzmannCriticalCorollary.lean) gives the classical corollary including uniform chaos with no separate existence or averaging assumption. The proof yields [two continuous spatial derivatives at every positive time](docs/Boltzmann.md#instantaneous-classical-regularity).

### Other kernels

The [soft-potential theorem](FengWangKac/BoltzmannSoftTheorem.lean) assumes that the solution divided by a single Maxwellian is bounded below by a positive constant and uniformly bounded in $C_b^2$, as in the manuscript. It makes no general global existence claim. The [Maxwell molecule theorem](FengWangKac/BoltzmannMaxwellTheorem.lean) includes the construction of the solution for its specified convolution data.

See [verified Boltzmann results](#verified-boltzmann-results) for the local theorems, examples and sharpness statements.

## Original Landau estimates

Let $H_N(t)=N^{-1}H(F_N(t)\mid f_t^{\otimes N})$ be the relative entropy per particle. Write $d_{N,k}(t)=\lVert F_{N,k}(t)-f_t^{\otimes k}\rVert_1$ for the distance of the first $k$ particles from the product. For every $N\ge 1$, $1\le k\le N$ and $t\ge 0$, [`OriginalRates`](FengWangKac/OriginalRates.lean) gives

$$
H_N(t)\le \frac K N e^{Kt\sqrt{\log N}},\qquad
d_{N,k}(t)\le 2\sqrt K\sqrt{\frac{k}{N}}\,e^{Kt\sqrt{\log N}/2}.
$$

The same theorem gives bounds uniform over all nonnegative times.

$$
\sup_{t\ge 0} H_N(t)\le D e^{-d(\log N)^{1/5}},\qquad
\sup_{t\ge 0}d_{N,k}(t)\le D\sqrt k\,e^{-d(\log N)^{1/5}}.
$$

The constants depend only on $H_0,I_0,L_0,L_1,L_2$ in [Assumption 1.2](FengWangKac/Initial.lean). The proof includes the intermediate inequalities $H_k(t)\le H_N(t)$ and $d_{N,k}(t)\le \sqrt{2kH_k(t)}$ for every block size, with $H_k$ the relative entropy per particle of the marginal.

### Which solutions are covered?

- **Landau equation.** [Landau.flow](FengWangKac/LandauReference.lean) is nonnegative and jointly continuous through time zero, smooth at positive times and solves $\partial_t f=(a*f):D^2 f+8\pi f^2$. It has unit mass and [locally bounded Fisher information](FengWangKac/MassFisherNorms.lean). Uniqueness holds in this class on $t\ge0$. [OriginalPaper](FengWangKac/OriginalPaper.lean) also gives the estimates directly for any such solution.
- **Equivalent continuity formulation.** [OriginalPaperTopology](FengWangKac/OriginalPaperTopology.lean) uses continuity into $C_0$ and $L^1$ together with nonnegativity, the smooth positive-time equation and the initial data. It derives mass conservation and the Fisher bound, and proves pointwise uniqueness.
- **Particle equation.** For each $N$, [KacWeakUniqueness](FengWangKac/KacWeakUniqueness.lean) constructs a solution and proves uniqueness up to equality almost everywhere at each time. The estimates apply to every [weak density solution](FengWangKac/Conservation.lean) starting almost everywhere from $f_0^{\otimes N}$. Particle Fisher bounds, symmetry and entropy contraction follow from the equation and initial datum.

## Selected Landau proof entry points

| Topic | Lean results |
| --- | --- |
| §1.2, mean-field limit | [OriginalLimitFromInitial](FengWangKac/OriginalLimitFromInitial.lean) gives uniform entropic and strong marginal convergence, weak convergence of the marginal laws and convergence in probability of the empirical measures. [EmpiricalRate](FengWangKac/EmpiricalRate.lean) gives a uniform deviation bound. |
| §1.2, conservation and the generator | [KacMomentumEnergy](FengWangKac/KacMomentumEnergy.lean) proves joint conservation in law. [KacProcessContinuous](FengWangKac/KacProcessContinuous.lean) constructs continuous paths with simultaneous conservation. [KacPathForward](FengWangKac/KacPathForward.lean) recovers the master equation for absolutely continuous one-time laws. |
| §2, one-particle estimates | [Lemma 2.1](FengWangKac/PreliminaryEstimates.lean) uses only $H_0,I_0,L_0$ and the requested moment order. [Initial Hessian control](FengWangKac/InitialHessianBound.lean) works without continuity of the initial Hessian. With the corresponding higher initial derivatives, [Proposition 2.6](FengWangKac/OrderedInitial.lean) and [Lemma 2.7](FengWangKac/LandauHigherInitial.lean) cover every finite order through time zero. |
| §3, energy localization | [Lemma 3.3](FengWangKac/HighEnergyEntropy.lean) bounds the weighted high-energy entropy by $C(L_0)e^{-2N}$. [Lemma 3.4](FengWangKac/LowEnergyWeak.lean) applies to every weak solution from the localized product datum. |
| §§4–5, defect | [Pair identities](FengWangKac/PairDefectSolution.lean), [rare events](FengWangKac/RareEventExtended.lean) and [Proposition 5.8](FengWangKac/Coercivity.lean) enter the [defect estimate](FengWangKac/LowEnergyDefect.lean). Coercivity includes repeated velocities and singular covariance matrices. |
| §6, uniform time | [Equilibrium relaxation](FengWangKac/SectionSixEquilibrium.lean), the [three-tail inequality](FengWangKac/SectionSixTail.lean), [change of reference](FengWangKac/SectionSixReference.lean) and [time comparison](FengWangKac/SectionSixComparison.lean) give the [cutoff argument](FengWangKac/SectionSixCutoff.lean). |

## Verified Boltzmann results

These results concern [*From Kac's particle system to the Boltzmann equation by relative entropy*](docs/Boltzmann.md). The [open results](#boltzmann-results-still-open-in-lean) above specify which inputs are still required.

### Particle laws and entropy estimates

[particle_limit](FengWangKac/BoltzmannParticleLimit.lean) constructs the weak particle law for $-3<\gamma\le 0$ under a Gaussian upper bound. It proves $L^1$ convergence at each time, exchangeability and preservation of the joint momentum and energy law. The [Boltzmann guide](docs/Boltzmann.md) also covers the first equation of the hierarchy, the two expressions for entropy production and the [integrated balance on invariant regions](FengWangKac/BoltzmannEntropyBalance.lean). The [bounded-frequency estimates](FengWangKac/BoltzmannBoundedFrequency.lean) include negative infinite production and the square-root bound for finite gain norm.

The proof uses [localized](docs/Boltzmann.md#localized-exponential-estimates) and [additive](docs/Boltzmann.md#additive-exponential-estimate) exponential bounds, the [multiplicative entropy estimate](docs/Boltzmann.md#multiplicative-entropy-estimate) and [Maxwell particle moment bounds](docs/Boltzmann.md#maxwell-particle-moments).

### Maxwell molecules and hard spheres

For cutoff Maxwell molecules [maxwell_continuum](FengWangKac/BoltzmannWildDensity.lean) constructs the solution from a Gaussian convolved with a subgaussian measure. Its [weighted relaxation estimate](FengWangKac/BoltzmannWeightedRelaxation.lean) controls two derivatives uniformly in the angular cutoff. The [finite-time entropy rate](FengWangKac/BoltzmannMaxwellRate.lean) holds for every solution in the cutoff class.

For $0\le\tau<a/2$ the [Maxwell theorem](FengWangKac/BoltzmannMaxwellTheorem.lean) gives $\sup_{t\ge0} H_N(t)\le K(a,\tau)/N$ without angular cutoff. It includes the [existence and uniqueness proof](docs/Boltzmann.md#removing-the-angular-cutoff-for-maxwell-molecules) for the conservative reference solution. The [Bobylev–Krook–Wu solutions](FengWangKac/BoltzmannBKWTheorem.lean) satisfy the same rate for every initial temperature $3/5<T_0<1$. The [marginal bound](FengWangKac/BoltzmannMaxwellMarginals.lean) is uniform in time. [Sharpness](FengWangKac/BoltzmannMaxwellSharpness.lean) holds at every positive time for anisotropic convolution data.

The [cutoff hard-potential theorem](FengWangKac/BoltzmannHardPotential.lean) gives the finite-time rate for $0<\gamma\le1$ under two-sided Gaussian bounds on the reference solution. For hard spheres, [HSE.rates](FengWangKac/BoltzmannHSERates.lean) starts from a measurable probability density with $c_0e^{-A_0|v|^2}\le f_0(v)\le C_0e^{-a_0|v|^2}$. It constructs a global conservative solution and proves the finite-time rates, $\sup_{t\ge0}H_N(t)\le P e^{-r\sqrt{\log N}}$ and the marginal estimates. The [proof of the Gaussian bounds](docs/Boltzmann.md#construction-from-the-initial-gaussian-bounds) includes both the uniform upper bound and the positive-time lower estimate.

[HSU.rates_any](FengWangKac/BoltzmannHSUUnique.lean) extends these conclusions to every conservative mild evolution with the same initial hypotheses. For a prescribed evolution with known envelopes, [hard_spheres_from_gaussians](FengWangKac/BoltzmannSphereGaussianRates.lean) derives the [uniform estimates](FengWangKac/BoltzmannSphereTheorem.lean) from the integrated equation and almost-everywhere Gaussian bounds. The [relaxation proof](docs/Boltzmann.md#continuum-inputs) computes the limiting Maxwellian from the initial moments.

### Soft and very soft potentials

For $-3<\gamma\le0$ the [soft potential theorem](FengWangKac/BoltzmannSoftTheorem.lean) proves $H_N(t)\le(e^{Ct}-1)/N$, uniqueness and all marginal bounds for [regular solutions](docs/Boltzmann.md#soft-potentials). For $-3<\gamma\le-2$ the [local theorem](FengWangKac/BoltzmannLocalTheorem.lean) constructs the conservative solution and gives all these estimates on a common positive interval for [Maxwellian initial data with a bounded positive profile and three bounded derivatives](docs/Boltzmann.md#a-conservative-solution-and-the-local-entropy-estimate) under a two-sided power law near grazing angles.

**Very soft potentials with general data.** [The local existence and rate theorem](FengWangKac/BoltzmannVerySoftTheorem.lean) starts from the initial upper Gaussian and two logarithmic derivative bounds. [Examples](docs/Boltzmann.md#examples-of-initial-data) include arbitrary nondegenerate Gaussians and their finite convex mixtures. The theorem supplies the conservative solution and the fourth- and third-power logarithmic estimates for one particle law. If $A_0<2a_0$ at time zero, the [short-time rate](FengWangKac/BoltzmannVerySoftInitialInverse.lean) is $K/N$ on an interval independent of $N$. [The contact inequalities](docs/Boltzmann.md#appendices-b-and-c-the-two-contact-inequalities) also yield the reference estimates throughout the interval of a bounded classical solution with positive-time regularity.

The [small-change production estimate](FengWangKac/BoltzmannSmallChanges.lean) allows two distinct Gaussian exponents and the [logarithmic derivative bounds of Section 9](docs/Boltzmann.md#small-velocity-changes). For very soft potentials the [integrated large-change gain criterion](docs/Boltzmann.md#the-integrated-gain-criterion) yields $K/N$ on finite intervals, in particular when $A<2a$ in the Gaussian bounds. The [short-time estimate](docs/Boltzmann.md#short-time-entropy-and-dissipation) controls entropy relative to the initial product and the integrated dissipation uniformly in particle number and cutoff.

The [finite-time logarithmic rate](docs/Boltzmann.md#the-fourth-root-theorem-and-the-finite-time-logarithmic-rate) is $K_T(1+\log N)^4/N$. For regular very soft solutions the [short-time argument](docs/Boltzmann.md#the-short-time-cubic-bound-for-regular-solutions) gives the [bound](FengWangKac/BoltzmannCubicRate.lean) $K_T(1+\log N)^3/N$ up to time $\min(T,N^{-5/6})$.

**Very soft potentials at large times.** [Uniform entropic chaos](FengWangKac/BoltzmannRelaxationUniform.lean) holds for regular solutions with a uniform Fisher bound after time one. The angular criterion of Imbert, Silvestre and Villani gives [Fisher monotonicity](docs/Boltzmann.md#fisher-monotonicity-for-the-constructed-solutions) for every solution in the integrated logarithmic class, including the constructed local solution. [Direct relaxation](docs/Boltzmann.md#direct-relaxation-from-a-fisher-bound) proves relative entropy and energy-weighted $L^1$ convergence without assuming a time-averaged convergence theorem.

### Lower bounds and the shrinking time interval

The [matching lower bound](docs/Boltzmann.md#a-single-schwartz-datum-for-the-lower-bound) constructs one centered Schwartz initial density of energy three. For every admissible bounded weak reference solution with an $O(t)$ increment in $L^1$, the [normalized entropy](FengWangKac/BoltzmannPacketTheorem.lean) is at least $c(\log N)^3/N$ at a sequence of shrinking times. [Retaining only large changes](docs/Boltzmann.md#retaining-only-large-changes) gives the same obstruction with a globally constructed positive reference density.

For the [Schwartz example](docs/Boltzmann.md#the-classical-schwartz-case) and its [constructed local solution](FengWangKac/BoltzmannPacketSharpLocal.lean), the upper and lower bounds on the supremum over $[0,N^{-5/6}]$ match for sufficiently large $N$. The same example [forces eighth-power growth](docs/Boltzmann.md#the-time-integrated-gain-obstruction) of the time-integrated large-change coefficient in the velocity radius. It also violates the proposed production estimate [at a fixed time for static tests](docs/Boltzmann.md#a-static-obstruction-to-the-production-estimate) and [after integration along the conditioned flows](docs/Boltzmann.md#integrated-production-along-the-actual-particle-flows).

The [second moment of the matching reference](docs/Boltzmann.md#second-moment-of-the-matching-reference) gives a sixth-power cost in the velocity radius under a local comparison of the pair likelihood. The [time-dependent comparison](docs/Boltzmann.md#evolution-of-the-matching-reference) bounds entropy on the conditioned energy sector for pair likelihoods satisfying the stated clock and finite difference estimates.

The exact logarithmic exponent on a fixed interval remains a research question in the manuscript. The shrinking-time example gives no lower bound at a fixed positive time.

## Build and verify

Install [elan](https://github.com/leanprover/elan). Lean and mathlib are pinned to v4.24.0.
Run these commands in the repository root.

```sh
lake exe cache get
lake build
lake test
```

If the default mathlib cache is unreachable, this release also supports `USE_FRO_CACHE=1 lake exe cache get`.
To build only the coercivity proof and its dependencies, use `lake build FengWangKac.Coercivity`.

[Checks.lean](Checks.lean) traverses the dependencies of declarations in every project module imported by [FengWangKac.lean](FengWangKac.lean). It rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`, including the axiom generated by an unfinished proof. Explicit mathematical hypotheses are visible in the theorem statements and require separate review.

The authors' source files for the subsequent manuscripts remain outside this repository. The [discussion draft](paper/) is a new exposition based on those results and the Lean development.
