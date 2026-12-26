# Kac's particle approximation

A Lean 4 formalization of work by Xuanrui Feng and Zhenfu Wang. The first paper is
[*Quantitative Kac's particle approximation for the Landau equation with Coulomb interactions*](https://arxiv.org/abs/2612.05077v1).
All section and result numbers refer to arXiv v1.

**Status** · The original paper is in progress. The finite-configuration coercivity theorem is proved. Both entropy rates and the marginal estimates are proved for the solution class below. The full paper and its parameter dependencies are still under review. The [proof guide](docs/ProofGuide.md) lists those hypotheses and the remaining work.

## Start with the main estimate

[Proposition 5.8](FengWangKac/Coercivity.lean) bounds the Coulomb collision form from below for every positive particle count. For the weights $\eta_i=(1+|v_i|^2)^{-3/2}$, Lean proves

$$
\frac{1}{N}\sum_{i<j}
\langle p_i-p_j,a(v_i-v_j)(p_i-p_j)\rangle
\geq \kappa\sum_i \eta_i |p_i^\perp|^2.
$$

Here $p^\perp$ removes translations and the velocity mode. The constant $\kappa$ is the sum of the two smallest eigenvalues of the weighted velocity covariance. The proof includes repeated velocities and singular covariance matrices.

Other entry points include [energy tails](FengWangKac/EnergyTail.lean), [entropy control of rare events](FengWangKac/RareEvent.lean) and [stationarity of the tensor Maxwellian](FengWangKac/Equilibrium.lean).

## Entropy and marginal estimates

[WeakParticleRates](FengWangKac/WeakParticleRates.lean) proves both entropy rates and both marginal rates for **every weak particle solution** whose initial law agrees with the product almost everywhere. The theorem `weak_particle_rates` chooses the three constants before the particle count and the solutions. [KacWeakUniqueness](FengWangKac/KacWeakUniqueness.lean) proves existence and uniqueness at that datum. [LandauUniqueness](FengWangKac/LandauUniqueness.lean) uses the first marginal to identify any two continuum solutions in the class below.

[ConstructedRates](FengWangKac/ConstructedRates.lean) proves both rates and all the marginal bounds for a particle solution constructed from the initial density. The theorem `constructed_particle_rates` has no particle hypotheses. The theorem `rates_of_bounded_particles` applies to any weak solution that is bounded uniformly in time on each fixed energy sublevel. [KacBoundedUniqueness](FengWangKac/KacBoundedUniqueness.lean) proves uniqueness in this class.

[LandauLocalRates](FengWangKac/LandauLocalRates.lean) proves Theorem 1.3, Corollary 1.4, Theorem 1.5 and Proposition 1.6 with constants depending only on $H_0,I_0,L_0,L_1,L_2$. The continuum assumptions are Assumption 1.2, the classical equation, smoothness at positive times and bounded $L^1$ and $L^\infty$ norms on every finite time interval. These bounds may depend on the solution. [LandauLocalNorms](FengWangKac/LandauLocalNorms.lean) also derives them from a fourth-order decay estimate on each interval.

[PreliminaryEstimates](FengWangKac/PreliminaryEstimates.lean) proves all four estimates of Lemma 2.1 with constants independent of the initial logarithmic derivative bounds. The moment order may be any nonnegative real number.

[InitialHessianBound](FengWangKac/InitialHessianBound.lean) proves the short-time Hessian estimate by comparison of second differences. This argument allows discontinuity of the initial Hessian. [FisherMonotonicity](FengWangKac/FisherMonotonicity.lean) proves that the one-particle Fisher information is nonincreasing, including at time zero. [LandauUniformProfile](FengWangKac/LandauUniformProfile.lean) derives the uniform Gaussian bounds.

[LandauTopology](FengWangKac/LandauTopology.lean) characterizes the local norm condition by continuity into $C_0$ and $L^1$ in the classical solution class. [OrderedInitial](FengWangKac/OrderedInitial.lean) proves Proposition 2.6 for any finite order with the corresponding initial logarithmic derivatives.

[LocalClassicalRates](FengWangKac/LocalClassicalRates.lean) gives another route with a continuous logarithmic Hessian through time zero. A Gaussian upper bound on each finite interval suffices. Unit mass and a local density bound or a local Fisher bound also give this envelope.

[BoundedLandauRates](FengWangKac/BoundedLandauRates.lean) provides an alternative proof of both entropy rates and all marginal bounds, including $N=1$. Given the initial bounds, the one-particle hypotheses are a classical probability solution, smoothness at positive times, continuity of the logarithmic Hessian up to time zero and a uniform density bound. The constants can still depend on this density bound.

[LocalLandauRelaxation](FengWangKac/LocalLandauRelaxation.lean) derives uniform bounds for every natural moment. The proof uses [weighted Fisher coercivity](FengWangKac/WeightedContinuum.lean), a [cutoff entropy estimate](FengWangKac/TruncatedGroundState.lean) and linear moment growth. The fourteenth moment then gives the [Gaussian upper estimate](FengWangKac/MomentQuadraticGaussian.lean). [UpperInputs](FengWangKac/UpperInputs.lean) gives the Gaussian lower bound and both logarithmic derivative estimates. [DirectDissipation](FengWangKac/DirectDissipation.lean) gives stretched exponential relaxation.

[LowEnergyEntropy](FengWangKac/LowEnergyEntropy.lean) proves the interval inequality of Lemma 3.4 for the localized law. [KacFisherPropagationInformation](FengWangKac/KacFisherPropagationInformation.lean) gives the normalized Fisher bound. The direct proof in [BoundedEntropyProof](FengWangKac/BoundedEntropyProof.lean) also works without invoking that bound.

[HighEnergyEntropy](FengWangKac/HighEnergyEntropy.lean) proves Lemma 3.3 for all $t\ge 0$. The weighted high-energy entropy is at most $C(L_0)e^{-2N}$. The low-energy entropy initially satisfies the bound $2e^{-2N}/N$. The proof uses a time-dependent heat regularization of the logarithm near time zero. The [proof guide](docs/ProofGuide.md#parameter-dependence-in-lemma-33) describes the comparison.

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

## Research sequence

1. **Original Landau–Coulomb paper.** Complete the proof from Assumption 1.2 and the stated solution concepts through Theorem 1.3, Corollary 1.4 and Theorem 1.5.
2. **Sharper Landau bounds.** After the original paper, establish the finite-time $1/N$ bound for normalized full entropy. Then treat Lacker's optimal local scale for the first $k$ particles, with unnormalized entropy of order $(k/N)^2$ and $L^1$ distance of order $k/N$. Include the sharpness question separately.
3. **Boltzmann.** After the Landau results, turn to *From Kac's particle system to the Boltzmann equation by relative entropy*.

The later manuscripts are research references for future stages. Their source files are kept outside this repository.
