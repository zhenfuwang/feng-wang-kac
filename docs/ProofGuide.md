# Proof guide for arXiv:2612.05077v1

[Paper](https://arxiv.org/abs/2612.05077v1) · [Lean imports](../FengWangKac.lean) · [Project overview](../README.md)

## What the current theorems establish

A **proved** entry is a Lean proof with the hypotheses described here. A **reduction** takes one or more results of the paper as explicit inputs. A **partial** entry covers only the specified part of a paper argument. This distinction matters for the main results, since their estimates depend on the evolution equations.

| Paper | Lean entry point | Scope |
| --- | --- | --- |
| §§1.1–1.3 | [Basic](../FengWangKac/Basic.lean) and [Kernel](../FengWangKac/Kernel.lean) | **Proved.** Product law normalization and permutation symmetry, Coulomb symmetry, radial degeneracy, the cross-product formula and positivity. |
| Definition 1.1 | [Entropy](../FengWangKac/Entropy.lean) | **Proved.** The finite real-valued entropy is nonnegative for unit masses with positive reference density and integrable entropy density. Convexity gives the two-branch transfer. |
| Assumption 1.2 and §2.1 | [Initial](../FengWangKac/Initial.lean) | **Proved** for the initial density. Continuity of the density and its classical logarithm gives positivity. Integrating a logarithmic gradient estimate against the density and comparing with the Maxwellian gives a Gaussian lower bound depending only on the gradient constant. |
| §2.1 | [Barrier](../FengWangKac/Barrier.lean) | **Reduction.** The parabolic comparison principle, finite-time barrier and exterior barrier give a uniform lower bound from the classical Landau equation, upper and radial coefficient bounds, and local convergence to equilibrium. The Gaussian upper estimate remains an input. |
| Definition 3.1 | [Cutoff](../FengWangKac/Cutoff.lean) | **Proved.** The transition function is smooth in the particle velocities. Both branch masses are positive. [WeakLocalization](../FengWangKac/WeakLocalization.lean) proves that both normalized branches solve the weak master equation with their respective supports. The localized density vanishes above the threshold. [BranchEntropy](../FengWangKac/BranchEntropy.lean) proves finiteness of both localized entropies from finiteness of the full entropy. |
| Lemma 3.2 | [EnergyTail](../FengWangKac/EnergyTail.lean) · `energy_tail_of_gaussian` | **Proved** from Gaussian product data for the weak master equation. [Conservation](../FengWangKac/Conservation.lean) proves zero radial flux. [ConservationLaw](../FengWangKac/ConservationLaw.lean) recovers the full energy distribution from smooth compactly supported tests. |
| Lemma 3.3 | [Localization](../FengWangKac/Localization.lean) · `normalizedEntropy_localized_of_gaussian` | **Reduction.** The low-energy initial entropy is at most $2e^{-2N}/N$. [HighEnergy](../FengWangKac/HighEnergy.lean) proves a weighted high-energy bound of $C e^{-2N}$ from the energy law, Gaussian bounds and contraction against the tensor Maxwellian. |
| Lemma 3.4 | [Defect](../FengWangKac/Defect.lean) and [ReferenceEvolution](../FengWangKac/ReferenceEvolution.lean) | **Partial.** The pair interaction equals the quotient of the pair generator on the tensor reference. The time derivative of the logarithmic product yields the mean defect under the divergence form of the Landau equation. The weak entropy inequality is still open. |
| End of §3 | [FiniteTime](../FengWangKac/FiniteTime.lean) · `finite_time_entropy_bound` | **Reduction.** Integral Grönwall comparison and the choice of velocity cutoff yield the finite-time rate for $N\ge 2$. |
| Definition 4.1 and Lemma 4.4 | [Flux](../FengWangKac/Flux.lean) and [FluxDerivative](../FengWangKac/FluxDerivative.lean) | **Proved** from bounds on the logarithmic gradient and Hessian. Includes antisymmetry, radial cancellation and a difference quotient bound away from the diagonal. |
| Lemma 4.5 | [FluxLarge](../FengWangKac/FluxLarge.lean) | **Proved** from the Gaussian upper and logarithmic derivative bounds, including the differentiation of the mean collision integral. |
| Definitions 5.1 and 5.3 | [Macroscopic](../FengWangKac/Macroscopic.lean) and [MacroscopicCovariance](../FengWangKac/MacroscopicCovariance.lean) | **Proved.** The thirteen coordinates are bounded and continuous. The empirical Schur complement agrees with the centered weighted covariance. |
| Lemma 5.2 | [MacroscopicCoercivity](../FengWangKac/MacroscopicCoercivity.lean) | **Proved** from a common Gaussian profile. The componentwise maximum norm defines the neighborhoods. The lower bounds apply to the weighted mass and the sum of the two smallest covariance eigenvalues. |
| Lemma 5.4 | [Deviation](../FengWangKac/Deviation.lean) and [DeviationMacroscopic](../FengWangKac/DeviationMacroscopic.lean) | **Proved.** Exponential moments give the exceptional-set bound with prefactor 26 and rate $\min(1,\delta/2)\delta/2$. Includes the entropy bounds for the actual exceptional set. |
| Proposition 5.5 | [RareEvent](../FengWangKac/RareEvent.lean) · `EntropyPair.binary_entropy`, `EntropyPair.rare_event_mass_le` | **Proved** for the finite-entropy densities in `EntropyPair`. Includes the supported case and an explicit constant for exponentially rare events. |
| Definition 5.7 | [Projection](../FengWangKac/Projection.lean) · `projected_unique` | **Proved.** The residual is linear in the test vectors and unique. See the coefficient qualification below. |
| Proposition 5.8 | [Coercivity](../FengWangKac/Coercivity.lean) · `anisotropic_coercivity` | **Proved** for every $N>0$, every configuration and every vector field on the particle labels. |
| Definition 5.9 and Lemma 5.10 | [ProjectedTests](../FengWangKac/ProjectedTests.lean) and [Dissipation](../FengWangKac/Dissipation.lean) | **Partial.** Orthogonal pairings, the pointwise Young inequality and integrated control of the projected Fisher information. The parallel term still needs integration by parts. |
| Lemma 6.1 | [Renyi](../FengWangKac/Renyi.lean) and [RenyiGaussian](../FengWangKac/RenyiGaussian.lean) | **Proved.** Change of reference, product factorization and a two-sided Rényi bound by a constant times the square root of the one-particle distance for Gaussian profiles. |
| Lemma 6.2 | [RenyiComparison](../FengWangKac/RenyiComparison.lean) and [RenyiEquilibrium](../FengWangKac/RenyiEquilibrium.lean) | **Reduction.** The integrating factor, optimized decay, one-particle Pinsker and the two changes of reference give comparison. Relaxation requires a differential inequality. Maxwellian contraction follows from weak well-posedness as explained below. |
| Corollary 1.4 and §6 | [UniformTime](../FengWangKac/UniformTime.lean) | **Reduction.** Derives the marginal factor from superadditivity and Pinsker, and the uniform rate from the finite-time estimate and entropy comparison. Includes scalar relaxation and Rényi bounds. |
| Theorems 1.3 and 1.5 | [Reduction](../FengWangKac/Reduction.lean) and [Limit](../FengWangKac/Limit.lean) | **Reduction.** Applies the preceding scalar estimates to normalized density integrals. Uniform convergence on the entire nonnegative time axis follows under uniform hypotheses. |

## How Proposition 5.8 fits together

1. [Kernel](../FengWangKac/Kernel.lean) defines the action of the Coulomb matrix, with value zero at the origin. The proof of `weighted_cross_le_coulomb` handles $v=w$ separately before comparing reciprocal powers of the distance.
2. [Projection](../FengWangKac/Projection.lean) constructs weighted means and removes the velocity mode by weighted least squares. All weights use the original velocities. Centering only changes the arguments of the covariance and the projection.
3. [PairSum](../FengWangKac/PairSum.lean) expands the ordered pair sum. The mixed term is bounded by expressing the Gram contribution as a sum of squares and using the vanishing weighted trace. This proves `centered_cross_bound`.
4. [Covariance](../FengWangKac/Covariance.lean) applies the real spectral theorem to the symmetric weighted covariance operator. The quadratic form of $(\mathrm{tr}\,Q)I-Q$ is bounded below by the sum of the two smallest eigenvalues times the squared norm. Equality holds along a top eigenvector of $Q$.
5. [Coercivity](../FengWangKac/Coercivity.lean) proves invariance of each cross product under projection and converts the ordered sum to the original $i<j$ sum with the factor $1/N$.
6. [Dissipation](../FengWangKac/Dissipation.lean) integrates the result wherever the density is positive and the spectral lower bound holds. A second factor $1/N$ gives the normalization in Lemma 3.4.

### A qualification to Definition 5.7

If all velocities equal $v$, replacing $(\lambda,\mu)$ by $(\lambda-dv,\mu+d)$ leaves every residual $p_i-\lambda-\mu v_i$ unchanged. The projection remains unique. The implementation takes the slope to be zero at zero variance. Theorems `projection_constant` and `projection_coefficients_unique` cover the constant and nonconstant cases, respectively. The coercivity theorem requires no extra hypothesis on the velocity configuration.

## Stationarity and weak well-posedness

[Equilibrium](../FengWangKac/Equilibrium.lean) proves that the tensor Maxwellian is stationary under the singular weak master equation for every particle count. The proof applies the generator identity to a test multiplied by a smooth radial function. [CoulombDivergence](../FengWangKac/CoulombDivergence.lean) regularizes the inverse cube of the separation and uses tangential cancellation. The smooth numerator has zero derivative at coincidence. The dominating inverse square is locally integrable by polar coordinates in three dimensions.

[MarkovWeak](../FengWangKac/MarkovWeak.lean) constructs the positive mass-preserving linear propagator and proves contraction against this stationary law. The explicit premise `WeakKacWellPosed N` requires existence and uniqueness for **all probability densities** in the specified weak formulation. This is stronger than uniqueness for the single product initial datum in the main theorem. Its applicability must still be justified or the argument restricted to a suitable class. [Exchangeable](../FengWangKac/Exchangeable.lean) uses only uniqueness at the product datum to prove permutation symmetry.

## Remaining dependencies of the main results

The exact interface is [`LocalizedFlow.Estimates`](../FengWangKac/Reduction.lean). The integrated defect is computed directly from the density, the mean collision flux and the pair interactions. The relative score field is still an input. Its identification with a weak logarithmic gradient remains open. In particular, the numerical bounds below are conditional.

- **Theorem 1.3.** Given Gaussian bounds, the weak Kac equation with product initial data, weak well-posedness as specified above, time integrability, weak entropy evolution and the defect estimate, `LocalizedFlow.finiteTime` yields $H_N(t)\le C N^{-1}\exp(Ct\sqrt{\log N})$. The proof uses $R=\sqrt{\log N/c}$ and $N\ge 2$. For $N=1$, [EntropyCeiling](../FengWangKac/EntropyCeiling.lean) gives a uniform constant without relaxation. The combined theorem is `LocalizedFlow.finiteTimeAll`. The change of reference through the Maxwellian proves finiteness of the full entropy at each time. No time differentiability of that entropy is needed.
- **Corollary 1.4.** The block argument in `marginalPinskerOfSuperadditivity` uses $\lfloor N/k\rfloor$ disjoint blocks. It yields $\sqrt{4k H_N}$ for the marginal distance without a divisibility assumption. [Pinsker](../FengWangKac/Pinsker.lean) proves the sharp inequality for finite-entropy densities. [Superadditivity](../FengWangKac/Superadditivity.lean) proves the entropy inequality for the two marginal integrals. [SuperadditivityMarginals](../FengWangKac/SuperadditivityMarginals.lean) derives both inequalities of the corollary for exchangeable densities satisfying the full entropy estimate. [MarginalRates](../FengWangKac/MarginalRates.lean) derives the finite-time and uniform marginal bounds for the actual weak solution, using the hypotheses of the respective full entropy estimates.
- **Theorem 1.5.** [RenyiFlow](../FengWangKac/RenyiFlow.lean) derives the comparison estimate in Lemma 6.2 from the preceding hypotheses and the one-particle relaxation inequality. This allows a split at $s=\sqrt{\log N}/(2C)$. The resulting bound is $K\exp(-d(\log N)^{1/5})$. The case $N=1$ follows by comparison at time zero. In `LocalizedFlow.uniformEntropyLimit`, the constants are fixed before the particle count tends to infinity.

## Next proofs in the original paper

1. Connect the classical Landau equation in [BarrierLandau](../FengWangKac/BarrierLandau.lean) to the entropy calculation and justify the weak well-posedness input.
2. Derive the Gaussian and logarithmic derivative estimates of Proposition 1.6 from Assumption 1.2.
3. Identify the weak score and prove Lemma 3.4. Formalize the collision-flux rewrite and velocity truncation in §4.
4. Prove the remaining exceptional and good configuration bounds, and the localization error estimates in §5. Assemble Proposition 3.5.
5. Derive the one-particle entropy dissipation estimate for relaxation. Discharge the remaining hypotheses of the reductions and check that constants depend only on the initial data specified in the paper.

The sharper Landau estimates and Boltzmann arguments are deferred until these goals are closed in order.
