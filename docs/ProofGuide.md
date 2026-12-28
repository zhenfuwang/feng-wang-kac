# Proof guide for arXiv:2612.05077v1

[Paper](https://arxiv.org/abs/2612.05077v1) · [Lean imports](../FengWangKac.lean) · [Project overview](../README.md)

## What the current theorems establish

Start with [`original_from_initial`](../FengWangKac/OriginalFromInitial.lean). This theorem chooses five positive constants $K,D,d,c,C$ from `InitialBounds` before the datum, particle count, particle trajectory, marginal order or observation time. It constructs the reference and particle solutions, proves uniqueness, and establishes the original rates, the marginal estimates and the one-particle Gaussian and logarithmic derivative bounds.

### Inputs and conclusions

- [`InitialDensity`](../FengWangKac/Initial.lean) is the classical interpretation of Assumption 1.2. The density is continuous and nonnegative, with unit mass, zero momentum, energy three, entropy $H_0$, Fisher information $I_0$ and upper bound $L_0 e^{-|v|^2/L_0}$. The logarithm and its gradient are differentiable with gradient bound $L_1\langle v\rangle$ and operator norm Hessian bound $L_2\langle v\rangle^2$. Here $\langle v\rangle=(1+|v|^2)^{1/2}$. The initial Hessian may be discontinuous.
- [Landau.flow](../FengWangKac/LandauReference.lean) is the constructed global Landau trajectory. It is nonnegative, jointly continuous through zero and jointly smooth at positive times. The [construction](Landau.md) gives unit mass, the coordinate equation $\partial_t f=(a*f):D^2 f+8\pi f^2$ for $t>0$ and locally bounded Fisher information. The same properties define the class for uniqueness. [original_paper_estimates](../FengWangKac/OriginalPaper.lean) applies directly to any trajectory in this class.
- [`IsWeakKacSolution`](../FengWangKac/Conservation.lean) describes probability densities at all nonnegative times. It tests against compactly supported smooth functions and includes spatial integrability of the generator against the density at almost every time, interval integrability of its expectation and the integrated equation. For every $N\ge1$ Lean constructs a solution starting from $f_0^{\otimes N}$ and proves uniqueness up to equality almost everywhere at each time. **Every** weak density solution with that initial law almost everywhere satisfies the estimates. No particle score, symmetry, entropy inequality or uniqueness is assumed.
- [`OriginalRates`](../FengWangKac/OriginalRates.lean) extends [`ParticleRates`](../FengWangKac/ConstructedRates.lean). Its `entropy_pair` field gives finite relative entropy at every time, `chain` records the intermediate marginal inequalities and `pointwise` gives the uniform estimates at each time. The inherited `finite` and `uniform` fields state the rates in the [overview](../README.md#original-landau-estimates). [`weak_entropy_bounds`](../FengWangKac/WeakEntropyBounds.lean) proves boundedness of the sets used in the suprema.

### Equation and solution class

[propagation_from_initial](../FengWangKac/OriginalLimitFromInitial.lean) constructs the full family of weak particle laws and gives the mean-field limits of Section 1.2 for any such family. The same module proves continuity of the reference in $C_0$ and $L^1$ up to the initial time.

[LandauNondivergence](../FengWangKac/LandauNondivergence.lean) defines the contraction in coordinates. `IsLandauSolution.of_mass` in [OriginalPaper](../FengWangKac/OriginalPaper.lean) justifies the integrals from continuity, nonnegativity and unit mass. `landau_nondivergence_iff` identifies this equation with existence of a diffusion frame satisfying `IsClassicalLandauSolution`. [LandauFrame](../FengWangKac/LandauFrame.lean) constructs the frame pointwise by positivity and symmetry. No regularity of a chosen square root is required. [LandauFluxEquivalence](../FengWangKac/LandauFluxEquivalence.lean) recovers the divergence equation at positive times under the spatial estimates established for the flow.

[MassFisherNorms](../FengWangKac/MassFisherNorms.lean) proves `IsClassicalLandauSolution.local_norms_of_mass_fisher`. The Hardy estimate, propagation of the sixteenth moment, the gradient estimate on bounded cylinders in [MassFisherTrace](../FengWangKac/MassFisherTrace.lean) and the density bound in [MassFisherCeiling](../FengWangKac/MassFisherCeiling.lean) yield [`LocallyBoundedLandau`](../FengWangKac/LandauLocalNorms.lean), uniform bounds on mass and density on every $0<t\le T$. This condition is used by `original_rates` and many section theorems.

Within the smooth positive-time class with the stated initial datum, [`IsClassicalLandauSolution.local_norms_iff_mass_fisher`](../FengWangKac/MassFisherRates.lean) proves that local norm control is equivalent to unit mass and Fisher information at most $I_0$ at every $t\ge0$. [LandauTopology](../FengWangKac/LandauTopology.lean) gives another characterization using continuity into $C_0$ and $L^1$. [`original_paper_estimates_of_continuity`](../FengWangKac/OriginalPaperTopology.lean) takes these two continuity assumptions and derives joint continuity, unit mass and the Fisher bound. Positive-time smoothness, nonnegativity, the equation and the initial data remain inputs. The same module proves `landau_unique_of_continuity`. [`IsLandauSolution.eqOn_of_local_norms`](../FengWangKac/LandauNondivergenceRates.lean) proves uniqueness of given continuum trajectories in this class by comparison through the [first marginal](../FengWangKac/LandauUniqueness.lean).

## Results by section

The table uses the solution class above for evolution results. Static results have their own spatial hypotheses. In particular, the finite and extended statements of Proposition 3.5 have different domains.

| Paper | Lean entry point | Scope |
| --- | --- | --- |
| §§1.1–1.3 | [Basic](../FengWangKac/Basic.lean) and [Kernel](../FengWangKac/Kernel.lean) | Product law normalization and permutation symmetry, Coulomb symmetry, radial degeneracy, the cross-product formula and positivity. |
| Definition 1.1 | [Entropy](../FengWangKac/Entropy.lean) | The finite real-valued entropy is nonnegative for unit masses with positive reference density and integrable entropy density. Convexity gives the two-branch transfer. |
| Assumption 1.2 and §2.1 | [Initial](../FengWangKac/Initial.lean) | Proved for the initial density. Continuity of the density and its classical logarithm gives positivity. Integrating a logarithmic gradient estimate against the density and comparing with the Maxwellian gives a Gaussian lower bound depending only on the gradient constant. |
| Lemma 2.1 | [PreliminaryEstimates](../FengWangKac/PreliminaryEstimates.lean) | Proved for the same Landau solution class as the main results. Choose $C$ using only $H_0,I_0,L_0$, then $C_k$ for any real $k\geq 0$. [PreliminaryProjection](../FengWangKac/PreliminaryProjection.lean) expresses the anisotropic lower bound using squared radial and transverse projections, including the origin. |
| §2.1 | [PreliminaryGaussian](../FengWangKac/PreliminaryGaussian.lean) and [FirstProfile](../FengWangKac/FirstProfile.lean) | The uniform Gaussian upper bound depends only on $H_0,I_0,L_0$. The lower bound and first logarithmic derivative bound also use $L_1$. |
| Lemma 2.2 | [PreliminaryAnisotropic](../FengWangKac/PreliminaryAnisotropic.lean) | The radial estimates and projected cubic estimate share one constant depending on $H_0,I_0,L_0$. The radial direction at zero may be any unit vector. The cubic bound holds everywhere with the bracket in the denominator, and with the speed in the denominator away from zero. |
| Lemma 2.3 | [BernsteinIdentity](../FengWangKac/BernsteinIdentity.lean) | Proved at positive times for a smooth positive solution with differentiable convolved coefficients. The identity includes the additional drift from the denominator. |
| Lemma 2.4 | [LandauDerivativeBernsteinGaussian](../FengWangKac/LandauDerivativeBernsteinGaussian.lean) and [BernsteinPropagation](../FengWangKac/BernsteinPropagation.lean) | [FirstBernstein](../FengWangKac/FirstBernstein.lean) supplies both Lemma 2.4 and Proposition 2.5 under the main solution hypotheses. The constants are fixed before the initial Hessian bound. The proof absorbs the Hessian term by spectral decomposition and estimates the cubic and reaction terms. |
| Proposition 2.5 | [BernsteinMaximum](../FengWangKac/BernsteinMaximum.lean) | Proved for time-dependent cutoffs, including maxima at the terminal time. [BernsteinCutoff](../FengWangKac/BernsteinCutoff.lean) supplies a family with uniformly bounded weighted error. |
| Proposition 1.6, gradient | [FirstProfile](../FengWangKac/FirstProfile.lean) · `gaussian_and_gradient` | The bound holds on $t\ge0$. [InitialBernstein](../FengWangKac/InitialBernstein.lean) supplies the initial gradient trace. |
| Proposition 2.6 | [OrderedInitial](../FengWangKac/OrderedInitial.lean) · `higher_logarithmic_estimates_of_initial` | For every finite $m\ge1$, assume `Ordered.Jets` through order $m$ for the initial logarithm and bounds $L_k\langle v\rangle^k$ on its ordered derivatives for $1\le k\le m$. A single constant controls all these orders for $t\ge0$. |
| Lemma 2.7 | [HigherDiffusionTensor](../FengWangKac/HigherDiffusionTensor.lean) and [LandauHigherInitial](../FengWangKac/LandauHigherInitial.lean) | With the Proposition 2.6 inputs, `landau_diffusion_estimates` bounds the order $k$ diffusion tensor by $B/\langle v\rangle^{k+1}$ simultaneously for $1\le k\le m$, including $t=0$. |
| Lemma 2.8 | [HigherBernsteinGaussian](../FengWangKac/HigherBernsteinGaussian.lean) and [LandauHigherEstimates](../FengWangKac/LandauHigherEstimates.lean) | `landau_higher_estimates` states the order $m$ differential inequality for $t>0$ in coordinates. Ellipticity absorbs the commutators with one derivative on the diffusion coefficient. |
| Proposition 1.6, Hessian | [InitialHessianBound](../FengWangKac/InitialHessianBound.lean) and [LogHessianFrobeniusRates](../FengWangKac/LogHessianFrobeniusRates.lean) | The main hypotheses suffice for the operator norm and Frobenius norm bounds at every $t\ge0$. The proof uses second differences and requires no joint trace of the Hessian. |
| Definition 3.1 | [Cutoff](../FengWangKac/Cutoff.lean) | The transition function is smooth in the particle velocities. Both branch masses are positive. [WeakLocalization](../FengWangKac/WeakLocalization.lean) proves that both normalized branches solve the weak master equation with their respective supports. The localized density vanishes above the threshold. [BranchEntropy](../FengWangKac/BranchEntropy.lean) proves finiteness of both localized entropies from finiteness of the full entropy. |
| Lemma 3.2 | [EnergyTail](../FengWangKac/EnergyTail.lean) · `energy_tail_of_gaussian` | Proved from Gaussian product data for the weak master equation. [Conservation](../FengWangKac/Conservation.lean) proves zero radial flux. [ConservationLaw](../FengWangKac/ConservationLaw.lean) recovers the full energy distribution from smooth compactly supported tests. |
| Lemma 3.3 | [HighEnergyEntropy](../FengWangKac/HighEnergyEntropy.lean) · `energy_branch_entropy` | The low-energy initial entropy is at most $2e^{-2N}/N$. For every $t\ge 0$ the weighted high-energy entropy is at most $C(L_0)e^{-2N}$. The constant is fixed before the remaining initial bounds, the particle count and both solutions. |
| Lemma 3.4 | [LowEnergyWeak](../FengWangKac/LowEnergyWeak.lean) · `IsWeakKacSolution.low_energy_interval_of_cutoff` | Every weak solution whose initial law agrees almost everywhere with the normalized cutoff product `lowEnergyProduct` satisfies the interval inequality. The dissipation and defect are separately integrable. `unique_lowEnergyProduct` proves uniqueness at this datum. |
| Proposition 3.5 | [DefectAllTimes](../FengWangKac/DefectAllTimes.lean) and [ExtendedDefect](../FengWangKac/ExtendedDefect.lean) | For every $t\ge0$ and $R>0$ there are ordinary and extended versions. [`low_energy_weak_defect`](../FengWangKac/LowEnergyDefect.lean) gives the ordinary estimate for the localized weak law at almost every positive time simultaneously for all radii. See the [domain and counterexample](#the-domain-of-proposition-35). |
| End of §3 | [FiniteTime](../FengWangKac/FiniteTime.lean) and [OriginalRates](../FengWangKac/OriginalRates.lean) | Integral Grönwall comparison and the velocity cutoff give the finite-time bound for $N\ge2$. The full rate theorem also covers $N=1$. |
| §4 pair averages | [PairDefectSolution](../FengWangKac/PairDefectSolution.lean) | `IsClassicalLandauSolution.pair_defect_laws` gives the full and both truncated partner integrals for **every** velocity, including at $t=0$. Pair divergences use distinct velocities. `pair_defect_time` identifies the full mean with the logarithmic time derivative at positive times. |
| Definition 4.1 and Lemma 4.4 | [Flux](../FengWangKac/Flux.lean) and [FluxDerivative](../FengWangKac/FluxDerivative.lean) | Proved from bounds on the logarithmic gradient and Hessian. Includes antisymmetry, radial cancellation and a difference quotient bound away from the diagonal. |
| Lemma 4.2 | [FluxRewrite](../FengWangKac/FluxRewrite.lean) and [DefectRelative](../FengWangKac/DefectRelative.lean) | A distributional score, low-energy support and reference regularity justify the integration by parts. Radial regularization treats the singular pair test. |
| Definition 4.3 | [FluxTruncation](../FengWangKac/FluxTruncation.lean), [FluxCutoff](../FengWangKac/FluxCutoff.lean) and [FluxTailDefect](../FengWangKac/FluxTailDefect.lean) | `fluxCutoff_uniform` controls the cutoff derivatives. `HasWeakRelativeScore.integratedDefect_split` separates the two flux contributions. |
| Lemma 4.5 | [FluxLarge](../FengWangKac/FluxLarge.lean) | Proved from the Gaussian upper and logarithmic derivative bounds, including the differentiation of the mean collision integral. |
| Lemma 4.6 and Proposition 4.7 | [FluxSmall](../FengWangKac/FluxSmall.lean) and [FluxTailEstimate](../FengWangKac/FluxTailEstimate.lean) | Proved with the displayed profile and regularity assumptions. The large-velocity estimate holds for $R\ge 1$ as in Proposition 4.7. |
| Definitions 5.1 and 5.3 | [Macroscopic](../FengWangKac/Macroscopic.lean) and [MacroscopicCovariance](../FengWangKac/MacroscopicCovariance.lean) | The thirteen coordinates are bounded and continuous. The empirical Schur complement agrees with the centered weighted covariance. |
| Lemma 5.2 | [MacroscopicCoercivity](../FengWangKac/MacroscopicCoercivity.lean) | Proved from a common Gaussian profile. The componentwise maximum norm defines the neighborhoods. The lower bounds apply to the weighted mass and the sum of the two smallest covariance eigenvalues. |
| Lemma 5.4 | [Deviation](../FengWangKac/Deviation.lean) and [DeviationMacroscopic](../FengWangKac/DeviationMacroscopic.lean) | Exponential moments give the exceptional-set bound with prefactor 26 and rate $\min(1,\delta/2)\delta/2$. Includes the entropy bounds for the actual exceptional set. |
| Proposition 5.5 | [RareEventGeneral](../FengWangKac/RareEventGeneral.lean) and [RareEventExtended](../FengWangKac/RareEventExtended.lean) | `RareEvent.Laws.binary_entropy` and `support_cost` allow arbitrary probability densities over a common measure, with event probability $0<p<1$ under the reference. `rare_event_mass_le` includes null events. The extended entropy permits singular laws and infinite entropy. `perParticle_eq_normalized` recovers the finite convention on `EntropyPair`. |
| Lemma 5.6 | [Exceptional](../FengWangKac/Exceptional.lean) | Proved for a density with a weak score, finite dissipation and support in the low-energy exceptional set. The entropy of a density supported on a rare set absorbs the coarse bound. |
| Definition 5.7 | [Projection](../FengWangKac/Projection.lean) · `projected_unique` | The residual is linear in the test vectors and unique. See the coefficient qualification below. |
| Proposition 5.8 | [Coercivity](../FengWangKac/Coercivity.lean) · `anisotropic_coercivity` | Proved for every $N>0$, every configuration and every vector field on the particle labels. |
| Definition 5.9 and Lemma 5.10 | [ProjectedTests](../FengWangKac/ProjectedTests.lean) and [ParallelBound](../FengWangKac/ParallelBound.lean) | `HasWeakRelativeScore.first_bound_expanded` gives the reduction on good configurations. The affine component of the singular pair flux cancels. A smooth extension permits distributional integration by parts. |
| Lemma 5.11 | [LargeNumbersGaussian](../FengWangKac/LargeNumbersGaussian.lean) | `law_of_large_numbers_gaussian` gives the squared-test bound $CR(H_N+1/N)$ for $R>0$ using low-energy support, finite entropy, a Gaussian reference profile and logarithmic derivative bounds. |
| Lemmas 5.12 and 5.13 | [ProjectedDefectEstimate](../FengWangKac/ProjectedDefectEstimate.lean) and [ProjectedDefect](../FengWangKac/ProjectedDefect.lean) | On good configurations, centering and concentration control the parallel term for finite-entropy low-energy laws with the specified $C^2$ reference bounds and macroscopic coercivity. `good_defect_estimate_all_radii` also uses a weak relative score and integrable dissipation. |
| End of §5 | [SmoothPartitionExistence](../FengWangKac/SmoothPartitionExistence.lean), [IMSIdentity](../FengWangKac/IMSIdentity.lean) and [IMSAllRadii](../FengWangKac/IMSAllRadii.lean) | The partition costs at most $\log(2)/N$ in normalized entropy and $O(N^{-2})$ in dissipation. `small_velocity_estimate_all_radii` retains half the dissipation for all $R>0$. The small flux vanishes for $2R\le1$. |
| Lemma 6.1 | [SectionSixReference](../FengWangKac/SectionSixReference.lean) and [SectionSixEquilibrium](../FengWangKac/SectionSixEquilibrium.lean) | The reference inequality and product factorization hold in both directions with the same Rényi increment. The sum of the two one-particle divergences is bounded by a constant times the square root of the $L^1$ distance. |
| Lemma 6.2 | [SectionSixComparison](../FengWangKac/SectionSixComparison.lean) and [SectionSixTail](../FengWangKac/SectionSixTail.lean) | `SectionSix.comparison` and `SectionSix.three_tail` use only $H_0,I_0,L_0,L_1$ to choose constants. The three-tail dissipation inequality is proved on the stated class of solutions. |
| Corollary 1.4 and §6 | [NormalizedMarginal](../FengWangKac/NormalizedMarginal.lean), [Pinsker](../FengWangKac/Pinsker.lean) and [OriginalRates](../FengWangKac/OriginalRates.lean) | Exact entropy per particle comparison and the finite-time and uniform distances hold for every $1\le k\le N$. |
| Theorems 1.3 and 1.5 | [OriginalPaper](../FengWangKac/OriginalPaper.lean), [OriginalRates](../FengWangKac/OriginalRates.lean) and [SectionSixCutoff](../FengWangKac/SectionSixCutoff.lean) | Both rates hold for every weak particle solution from the product law almost everywhere, including $N=1$. The constants precede the solutions and particle count. |

## The domain of Proposition 3.5

Fix a reference density $f$ and a probability density $F$ supported almost everywhere on the low-energy set. Write $H_N=N^{-1}H(F\mid f^{\otimes N})$. The quantity on the left is the integral of `meanFieldDefect f` against $F$. Its sign matters. The real-valued theorem proves **absolute integrability** as well as the bound

$$
\int \mathrm{meanFieldDefect}(f,V)F(V)\,dV
\le D_N(F\mid f^{\otimes N})+CR(H_N+1/N)+C e^{-cR^2}
\quad(R>0).
$$

1. **Finite case.** [`HasWeakRelativeScore`](../FengWangKac/FluxRewriteScore.lean) asks for $F P_i\in L^1$ for each particle and the distributional identity against every compactly supported $C^1$ vector field. [`ims_relative_defect_estimate`](../FengWangKac/DefectRelative.lean) uses this score, finite entropy and integrability of the relative collision form. The reference has a Gaussian profile, $C^2$ regularity and logarithmic derivative bounds. `HasWeakRelativeScore.absolute_iff_relative` establishes the equivalence of integrability of the absolute and relative collision costs on this set. [`defect_estimate_of_local_norms`](../FengWangKac/LowEnergyDefect.lean) supplies the reference assumptions at each positive time, with constants uniform in time, radius and particle count.
2. **Extended case.** [ExtendedDissipation](../FengWangKac/ExtendedDissipation.lean) defines `FiniteRelativeDissipation` by the existence of a weak relative score with integrable collision cost. [RelativeScoreUnique](../FengWangKac/RelativeScoreUnique.lean) makes the value independent of that choice. Outside this domain the dissipation is $+\infty$. The extended defect takes the value $+\infty$ whenever the integrand fails to be absolutely integrable. [`extended_defect_estimate`](../FengWangKac/ExtendedDefect.lean) uses these conventions and the extended per-particle entropy. If the right side is finite the ordinary inequality applies. Otherwise the extended inequality has infinite right side.
3. **Evolution.** The score in [Lemma 3.4](../FengWangKac/LowEnergyWeak.lean) exists for each time for every weak solution from the normalized cutoff product. [LowEnergyEntropyEvolution](../FengWangKac/LowEnergyEntropyEvolution.lean) also supplies the unordered pair identity for the localized law. The finite dissipation needed for the integrated argument holds almost everywhere in time. This application makes no assertion about the entropy evolution of an arbitrary initial density supported on the same set.

### The initial reference

The $C^2$ argument above applies directly at positive times. [`defect_estimate_of_flux` and `defect_estimate_all_times`](../FengWangKac/DefectAllTimes.lean) also cover an initial reference whose score is differentiable with a pointwise derivative bound, even when the logarithmic Hessian is discontinuous. [SmoothProfile](../FengWangKac/SmoothProfile.lean) smooths the logarithm, exponentiates and normalizes. It proves pointwise convergence of the density, logarithmic gradient and logarithmic Hessian with common Gaussian and derivative bounds. [DefectApproximation](../FengWangKac/DefectApproximation.lean) keeps the absolute particle score fixed while changing the reference. The [entropy](../FengWangKac/EntropyReferenceLimit.lean), [dissipation](../FengWangKac/DissipationReferenceLimit.lean) and [integrated defect](../FengWangKac/DefectLimitIntegrated.lean) pass to the limit. This proves the finite-domain bound through $t=0$ with constants uniform in the trajectory, particle count, radius and time.

### A two-particle obstruction at the paper's threshold

[`DefectObstruction.obstruction_at_threshold`](../FengWangKac/DefectObstructionDissipation.lean) uses a [centered Gaussian](../FengWangKac/DefectObstructionGaussian.lean) with precision eigenvalues $2,4/5,4/5$. Its variances sum to three and it satisfies `InitialDensity`. Take

$$
F(v,w)=Z^{-1}\mathbf 1_{\{\langle v\rangle^2+\langle w\rangle^2\le10\}}
\,|v-w|^{-2}
$$

off the diagonal and put $F=0$ on the diagonal. The support lies in `lowEnergy 5 2`. The bound `threshold_ge_five` puts it inside `lowEnergy (energyThreshold a.L₀) 2` for the **same** initial datum. Its relative entropy and its integrated collision cost computed with the classical almost-everywhere relative score are finite.

For $r=|v-w|>0$ and $e=(v-w)/r$, the [two-particle defect](../FengWangKac/DefectObstructionKernel.lean) has leading term $\frac{3}{5r}(3e_1^2-1)$ and bounded remainder on the support. Multiplication by $F$ produces a signed inverse cube of the distance. [Shrinking balls](../FengWangKac/DefectObstructionMass.lean) in each angular region and [`both_parts_infinite`](../FengWangKac/DefectObstruction.lean) show that the positive and negative parts each integrate to $+\infty$. Thus the signed Lebesgue integral is undefined. `no_weak_relative_score` proves that this $F$ lacks the distributional score required above. This static example rules out an unrestricted reading based only on the pointwise derivative cost. It leaves the estimates along the localized weak trajectory intact.

## How Proposition 5.8 fits together

For $\eta_i=\langle v_i\rangle^{-3}$, the weighted projection removes translations and the velocity mode. If $\kappa$ is the sum of the two smallest eigenvalues of the weighted velocity covariance, the result is

$$
\frac{1}{N}\sum_{i<j}
\langle p_i-p_j,a(v_i-v_j)(p_i-p_j)\rangle
\geq \kappa\sum_i \eta_i |p_i^\perp|^2.
$$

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

[KacResolventConvex](../FengWangKac/KacResolventConvex.lean) proves weighted dissipativity from a convex chain rule. [KacEuler](../FengWangKac/KacEuler.lean) constructs a weak trajectory from implicit steps. [KacRadialTrajectory](../FengWangKac/KacRadialTrajectory.lean) realizes it in a finite radial measure. [KacProbability](../FengWangKac/KacProbability.lean) adds the stationary center and uses radial tests to recover the mass. [KacProductExistence](../FengWangKac/KacProductExistence.lean) chooses the midpoint and half-difference of two Gaussian envelopes. Existence uses no uniqueness hypothesis. [KacProductComparison](../FengWangKac/KacProductComparison.lean) transfers comparison using exactly uniqueness at the prescribed initial law.

[KacWeakUniqueness](../FengWangKac/KacWeakUniqueness.lean) proves `InitialDensity.exists_unique_weak_kac` and `IsWeakKacSolution.unique_product` for every positive particle count at the product law. [KacReciprocalLaw](../FengWangKac/KacReciprocalLaw.lean) establishes weighted contraction of $x\mapsto(1+x)^{-1}-1$ for arbitrary probability-valued weak solutions. The weighted commutator estimate in [KacRoundErrorWeighted](../FengWangKac/KacRoundErrorWeighted.lean) cancels the density factor against the denominator in the entropy estimate. [KacReciprocalMajor](../FengWangKac/KacReciprocalMajor.lean) removes the remaining error using almost everywhere convergence and conservation of the mass of the moving majorant. [KacReciprocalRigidity](../FengWangKac/KacReciprocalRigidity.lean) proves strict rigidity of the Maxwellian by its supporting tangent. [KacProductUniqueness](../FengWangKac/KacProductUniqueness.lean) compares two arbitrary solutions with the bounded reference solution constructed from their common datum.

[Exchangeable](../FengWangKac/Exchangeable.lean) derives permutation symmetry from uniqueness at the product datum. [KacEnvelopeDrop](../FengWangKac/KacEnvelopeDrop.lean) proves entropy contraction using the propagated envelopes. The separate [MarkovWeak](../FengWangKac/MarkovWeak.lean) argument assumes well-posedness at all probability densities. The main theorem needs only the product result proved above.

[KacFisherPropagationSolution](../FengWangKac/KacFisherPropagationSolution.lean) passes the componentwise Fisher bounds of the collision scheme to weak trajectories. With the local density bounds supplied by `IsWeakKacSolution.product_envelope`, [KacFisherPropagationInformation](../FengWangKac/KacFisherPropagationInformation.lean) constructs weak scores and proves that the normalized Fisher information of any representative is at most $I_0$ at every nonnegative time.

The [bounded particle argument](../FengWangKac/BoundedParticleRates.lean) also derives the rates without using Fisher propagation. It applies the defect estimate to smooth approximations and then passes to the limit.

1. [KacAngularGenerator](../FengWangKac/KacAngularGenerator.lean) writes the generator as a sum of angular squares. [KacAngularFlux](../FengWangKac/KacAngularFlux.lean) uses rotation invariance of a radial mollifier to pass angular derivatives through convolution. [KacRoundErrorSum](../FengWangKac/KacRoundErrorSum.lean) controls the commutator with the inverse cube of the pair distance.
2. [KacRoundTime](../FengWangKac/KacRoundTime.lean) proves the chain rule and the endpoint limits. [KacAngularEstimate](../FengWangKac/KacAngularEstimate.lean) bounds the weighted smooth dissipation up to an arbitrarily small relative error, a commutator and the diagonal cutoff cost. [IteratedComparison](../FengWangKac/IteratedComparison.lean) first removes mollification at fixed cutoff and then removes the cutoff. The zero test gives [entropy contraction](../FengWangKac/BoundedEntropyDrop.lean).
3. [SmoothParticleTested](../FengWangKac/SmoothParticleTested.lean) applies Proposition 3.5 to the normalized approximation. [BoundedLogTest](../FengWangKac/BoundedLogTest.lean) supplies the moving logarithmic test. [BoundedEntropyProof](../FengWangKac/BoundedEntropyProof.lean) combines both inequalities without passing the score to the limit. [BoundedEntropyRates](../FengWangKac/BoundedEntropyRates.lean) gives both rates.

## Parameter dependence in Lemma 3.3

The comparison with the Maxwellian in the paper uses a uniform lower Gaussian for the reference solution. [ReferenceFloorInitial](../FengWangKac/ReferenceFloorInitial.lean) rules out deriving such a bound at time zero from $L_0$ alone. [ReferenceFloorEntropy](../FengWangKac/ReferenceFloorEntropy.lean) gives a static example even under the energy-law and Maxwellian entropy constraints. This example does not solve the evolution equations.

[ShortTailTensor](../FengWangKac/ShortTailTensor.lean) bounds the unnormalized high branch, multiplied by an exponential energy weight, by $e^{-2N}$ times a Gaussian probability product. [ShortFisher](../FengWangKac/ShortFisher.lean) differentiates the integral of the square root and combines the resulting coercive bound with monotonicity. [LateFloor](../FengWangKac/LateFloor.lean) transfers a local positive lower bound to any velocity by moving a ball. The cost grows as the fifth power of the velocity bracket. [LateEntropy](../FengWangKac/LateEntropy.lean) absorbs this power with the spare energy weight.

For $0<t=3s\le 1/(64\pi L_0)$ let $D_r=(1-\Phi_N)F_N(r)$ and let $P_b$ be heat convolution at scale $b$. [ShortLogComparison](../FengWangKac/ShortLogComparison.lean) compares the two endpoints of

$$
A(a,r,b)=\int D_r(V)\sum_i P_b(\log f_a)(v_i)\,dV.
$$

1. [ShortLogEnds](../FengWangKac/ShortLogEnds.lean) passes from $(0,0,0)$ to $(s,0,s)$ and from $(2s,3s,s)$ to $(3s,3s,0)$. On these segments the particle law is fixed. [ShortHeat](../FengWangKac/ShortHeat.lean) controls the time integral of the weighted Fisher information of the smoothed marginals. [ShortHeatEndpoint](../FengWangKac/ShortHeatEndpoint.lean) justifies the zero-scale limits.
2. [ShortMiddle](../FengWangKac/ShortMiddle.lean) connects the two inner endpoints. The positive term from differentiating the reference in [ShortLogTest](../FengWangKac/ShortLogTest.lean) absorbs the corresponding term in the collision generator bound of [ShortPairIntegral](../FengWangKac/ShortPairIntegral.lean). The remaining cost is bounded over the middle interval, uniformly as $s$ decreases to zero.
3. The resulting inequality $A(0,0,0)\le A(t,t,0)+C(L_0)N e^{-2N}$ combines with entropy contraction in [ShortTailTransfer](../FengWangKac/ShortTailTransfer.lean). [ShortTailInitial](../FengWangKac/ShortTailInitial.lean) treats time zero. The short interval overlaps the range $t\ge 1/(128\pi L_0)$ of the later estimate.

## One-particle estimates and initial regularity

[InitialHessianBound](../FengWangKac/InitialHessianBound.lean) supplies the initial estimate used by [LandauUpperTraceRates](../FengWangKac/LandauUpperTraceRates.lean). For each $R$ there is a $\delta_R>0$ such that on $0<t\le\delta_R$ and $|v|\le R$,

$$
\frac{\sum_{i,j}|\partial_{ij}f(t,v)|^2}{f(t,v)^2\langle v\rangle^4}
\le 3(L_2+L_1^2)^2+1.
$$

1. [InitialBernstein](../FengWangKac/InitialBernstein.lean) subtracts the affine approximation of the initial density. Comparison on $[T/2,T]$ gives a gradient error of order $\sqrt{T}$ on compact sets.
2. [InitialSecondLocal](../FengWangKac/InitialSecondLocal.lean) uses the gradient dissipation to bound the Hessian on every bounded velocity set.
3. [InitialCoupling](../FengWangKac/InitialCoupling.lean) matches diffusions at $x$ and $x\pm h$ up to quadratic error in the increment. The spatial penalty in [InitialDifferencePropagation](../FengWangKac/InitialDifferencePropagation.lean) absorbs the coarse bound on the boundary. At the center it disappears in the limit of small increments.
4. [InitialSharp](../FengWangKac/InitialSharp.lean) passes from directional bounds to the normalized square. [HigherTrace](../FengWangKac/HigherTrace.lean) starts the maximum principle at positive times within the resulting windows. No derivative continuity at time zero is imposed.

[FisherMonotonicity](../FengWangKac/FisherMonotonicity.lean) proves the one-particle Fisher bound. [FisherVariation](../FengWangKac/FisherVariation.lean) differentiates the information, and [FisherPair](../FengWangKac/FisherPair.lean) expresses its derivative as a symmetric integral. The centered product is even in the relative velocity. [RotationGap](../FengWangKac/RotationGap.lean) uses the even polynomial spectrum to obtain the nonlinear angular inequality with constant $12/5$. [RotationJointCutoff](../FengWangKac/RotationJointCutoff.lean) bounds the combined cutoff errors by a multiple of the entropy dissipation times the square of the cutoff scale. [FisherSign](../FengWangKac/FisherSign.lean) removes the cutoff. Continuity extends the sign argument to the initial time.

[MomentNear](../FengWangKac/MomentNear.lean), [MomentSplit](../FengWangKac/MomentSplit.lean), and [MomentEntropyGrowth](../FengWangKac/MomentEntropyGrowth.lean) give linear moment growth without a global density ceiling. [EntropyCoercivity](../FengWangKac/EntropyCoercivity.lean) gives the lower coefficient estimate. [FisherHardy](../FengWangKac/FisherHardy.lean) and [FisherCoefficient](../FengWangKac/FisherCoefficient.lean) give the upper estimates. [FisherWeightedCeiling](../FengWangKac/FisherWeightedCeiling.lean) bounds the density by a sixth-degree weight. [PolynomialEntropy](../FengWangKac/PolynomialEntropy.lean) gives uniform moments, and [FisherCeilingLocal](../FengWangKac/FisherCeilingLocal.lean) yields a uniform density ceiling.

The constants in Lemma 2.1 require an extra step. Up to $\tau=(64\pi L_0)^{-1}$, [ShortCeiling](../FengWangKac/ShortCeiling.lean) gives $f\leq 2L_0$. At later times, [PreliminaryRamp](../FengWangKac/PreliminaryRamp.lean) multiplies the squared gradient by $1-e^{-t}$. This removes the initial derivative from the maximum estimate. [FisherScoreCeiling](../FengWangKac/FisherScoreCeiling.lean) applies the two bounds first to the weighted supremum, then to the ordinary supremum. [PreliminaryMomentReal](../FengWangKac/PreliminaryMomentReal.lean) bounds each real moment by an integer moment.

[PreliminaryGaussian](../FengWangKac/PreliminaryGaussian.lean) proves a Gaussian upper bound depending only on $H_0,I_0,L_0$. Up to time one a growing Gaussian suffices. After time one a delayed gradient estimate and the seventeenth moment give a quadratic velocity tail. A stationary exterior comparison yields the claimed bound. [FirstProfile](../FengWangKac/FirstProfile.lean) adds $L_1$ to obtain the Gaussian lower bound and the bound on the first logarithmic derivative.

[LogHessianFrobenius](../FengWangKac/LogHessianFrobenius.lean) bounds the Frobenius norm by $\sqrt3$ times the operator norm. [LogHessianFrobeniusRates](../FengWangKac/LogHessianFrobeniusRates.lean) absorbs this factor into the common constant of Proposition 1.6.

### Higher derivatives through the initial time

[Landau.higher_from_initial](../FengWangKac/LandauHigherFlow.lean) gives Proposition 2.6 and Lemmas 2.7 and 2.8 for the same constructed Landau flow using only the original datum and the higher initial logarithmic derivatives.

[OrderedInduction](../FengWangKac/OrderedInduction.lean) couples consecutive orders. [OrderedLogBounds](../FengWangKac/OrderedLogBounds.lean) converts between logarithmic derivatives and ordinary derivatives divided by the density. [OrderedTrace](../FengWangKac/OrderedTrace.lean) supplies lower-order traces by interpolation. For the top order [OrderedInitial](../FengWangKac/OrderedInitial.lean) uses local Bernstein bounds and coupled second differences. These arguments use the initial derivatives through the prescribed finite order, with no continuity assumption on the top derivative.

[`higher_density_estimates`](../FengWangKac/LandauHigherEstimates.lean) supplies the relative bounds on the ordinary density derivatives. [HigherDiffusionTensor](../FengWangKac/HigherDiffusionTensor.lean) estimates the differentiated kernel using the lower derivative bounds near the singularity and homogeneity far from it. At $t=0$ [LandauHigherInitial](../FengWangKac/LandauHigherInitial.lean) constructs the convolved coefficient from the density directly. The differential inequality for the normalized derivative square in `landau_higher_estimates` is asserted only at positive times.

## Marginals and uniform time

### Exact block inequality

Let $H_k$ denote the entropy of the first $k$ particles relative to $f^{\otimes k}$, divided by $k$. [ConditionalEntropy](../FengWangKac/ConditionalEntropy.lean) proves the chain rule, and [ConditionalCost](../FengWangKac/ConditionalCost.lean) controls the conditional contribution. [`ExchangeableDensity.block_entropy`](../FengWangKac/NormalizedMarginal.lean) inducts on $k$ by conditioning on the first particle, starting with the one-particle block inequality. This yields $H_k\le H_N$ even when $k$ does not divide $N$. With $d_{N,k}$ the $L^1$ marginal distance, [`OriginalRates.chain`](../FengWangKac/OriginalRates.lean) records

$$
d_{N,k}(t)\le\sqrt{2kH_k(t)}
\le\sqrt{2kH_N(t)}
\le\sqrt{4kH_N(t)}
\le 2\sqrt K\sqrt{k/N}\,e^{Kt\sqrt{\log N}/2}.
$$

### Equilibrium comparison in §6

Write $M$ for the unit Maxwellian and $h(t)=H(f_t\mid M)$. The constants in [`SectionSix.equilibrium`](../FengWangKac/SectionSixEquilibrium.lean), [`SectionSix.comparison`](../FengWangKac/SectionSixComparison.lean) and [`SectionSix.three_tail`](../FengWangKac/SectionSixTail.lean) are chosen using only $H_0,I_0,L_0,L_1$.

1. [GaussianPoincare](../FengWangKac/GaussianPoincare.lean), [GroundState](../FengWangKac/GroundState.lean), [Continuum](../FengWangKac/Continuum.lean) and [DissipationCutoff](../FengWangKac/DissipationCutoff.lean) give a [direct dissipation estimate](../FengWangKac/DirectDissipation.lean). For $R>0$ and $t>0$, `EquilibriumBounds.dissipation` bounds the Coulomb entropy dissipation from below by $d R^{-3}(h(t)-A e^{-dR^2})$. The entropy identity gives `EquilibriumBounds.two_scale` and then $h(t)\le 2A e^{-dt^{2/5}}$.
2. [SectionSixTail](../FengWangKac/SectionSixTail.lean) also recovers `CarrapatosoBound` on this class. The [three error integrals](../FengWangKac/RelaxationTail.lean) on $\langle v\rangle\ge R$ have integrands $f\log f$, $C\langle v\rangle^2 f$ and $CM$. The second compensates for the negative part of the first. After rescaling the radius, `maxwellian_tail_lower` controls the Gaussian error by the third. The proof derives this inequality at every positive time without taking it as an input.
3. [SectionSixReference](../FengWangKac/SectionSixReference.lean) proves `SectionSix.reference` and `ParticleComparison.references`, including the entropy split, variational bound and exact product factorization. Pinsker and the two-sided Rényi comparison yield decay of the sum of the divergences at rate $e^{-(d/4)t^{2/5}}$. [SectionSixComparison](../FengWangKac/SectionSixComparison.lean) combines these bounds with `IsWeakKacSolution.product_maxwellian_contraction` to give $H_N(t)\le C H_N(s)+C e^{-c s^{2/5}}$ whenever $0\le s\le t$.
4. [`SectionSix.cutoff`](../FengWangKac/SectionSixCutoff.lean) takes $s=\sqrt{\log N}/(2K)$ using the finite-time constant $K$. The short-time endpoint bound equals $K/\sqrt N$. On the remaining interval the comparison gives $D e^{-d'(\log N)^{1/5}}$ for suitable constants. Both suprema have explicit upper bounds, including $N=1$ when $s=0$.

## Mean-field limit in Section 1.2

[OriginalPropagation](../FengWangKac/OriginalPropagation.lean) proves `original_propagation` for the same coordinate equation as `original_paper_estimates`. The proof constructs a family for all positive particle counts. Every such weak evolution from the product law satisfies the following conclusions.

- [MarginalLimits](../FengWangKac/MarginalLimits.lean) proves convergence of the relative entropy per particle to zero and convergence of each fixed marginal in $L^1$, uniformly for $t\ge 0$. [MarginalProbability](../FengWangKac/MarginalProbability.lean) turns the latter into weak convergence of probability measures. The sequence of order $k$ is extended by the product law at $N<k$.
- [TensorWeak](../FengWangKac/TensorWeak.lean) proves that products of continuous functions bounded by one determine weak convergence. Finite sums of products approximate open sets from below on inner compact sets. [EmpiricalChaos](../FengWangKac/EmpiricalChaos.lean) proves the equivalence between tensor tests and convergence of empirical averages in probability under exchangeability. The reverse implication bounds the cost of a repeated label by $2k/N$ at the induction step.
- [EmpiricalMeasure](../FengWangKac/EmpiricalMeasure.lean) passes from individual tests to neighborhoods in the weak topology. Theorem `weakChaos_iff_empiricalLaw` gives both directions for exchangeable probability densities and a positive target density. Theorem `Propagation.empiricalLaw` specializes this to the particle solutions. Neither the equivalence nor the definition of convergence in probability requires a common sample space for different particle counts.

For a continuous test $|\varphi|\le 1$, $N\ge2$ and $\varepsilon>0$, [EmpiricalRate](../FengWangKac/EmpiricalRate.lean) gives the following bound at every nonnegative time. Here $D,d$ are the constants in the uniform marginal estimate.

$$
\Pr\!\left(\left|\frac1N\sum_i\varphi(V_t^i)-\int \varphi f_t\right|\ge\varepsilon\right)
\le \frac{2/N+D(\sqrt 2+2)\exp(-d(\log N)^{1/5})}{\varepsilon^2}.
$$

## Conservation and the stochastic formulation

[KacMomentumEnergy](../FengWangKac/KacMomentumEnergy.lean) proves that the joint law of total momentum and total kinetic energy is constant along every weak solution. [KacDiffusion](../FengWangKac/KacDiffusion.lean) constructs the positive square root, proves tangency and checks the pairwise momentum and energy cancellations. [KacDiffusionGenerator](../FengWangKac/KacDiffusionGenerator.lean) identifies the Itô and divergence generators off the diagonals and almost everywhere. Their forward equations agree for probability densities.

[KacPathBasic](../FengWangKac/KacPathBasic.lean) states the integrated martingale identity tested against bounded continuous functions of the initial configuration. [KacPathConservation](../FengWangKac/KacPathConservation.lean) and [KacPathDiffusion](../FengWangKac/KacPathDiffusion.lean) show that for almost surely continuous paths satisfying that identity, total momentum and kinetic energy are conserved for all nonnegative times on one event of full measure. This argument needs no density assumption. For absolutely continuous one-time laws, [KacPathForward](../FengWangKac/KacPathForward.lean) proves the weak master equation for their Radon–Nikodym densities. [KacPathProduct](../FengWangKac/KacPathProduct.lean) transfers the initial law and supplies the exact input to the propagation theorem.

[KacProcessFromInitial](../FengWangKac/KacProcessFromInitial.lean) constructs a continuous Markov process from Assumption 1.2 and proves the integrated identity for all bounded measurable functions of the past. Its one-time laws are exactly the unique weak particle solution. The [path construction](ParticlePaths.md) derives a fourth-moment bound near collisions and constructs a continuous modification. The [stochastic integral construction](StochasticIntegrals.md) treats predictable multipliers by mean-square approximation. [KacDriven](../FengWangKac/KacDriven.lean) identifies independent Brownian drivers and proves the antisymmetric stochastic equation for all times on one event of probability one. [KacStochasticSolution](../FengWangKac/KacStochasticSolution.lean) constructs this weak stochastic solution from Assumption 1.2 for every positive particle number. [KacStochasticRates](../FengWangKac/KacStochasticRates.lean) gives both the original and sharp estimates for its density laws. The density proofs of Theorems 1.3 and 1.5 are independent of the stochastic formulation.
