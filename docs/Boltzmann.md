Warning: truncated output (original token count: 43317)
Total output lines: 1253

# From Kac's particle system to the Boltzmann equation by relative entropy

This guide follows the Boltzmann manuscript by Xuanrui Feng and Zhenfu Wang. Theorems here live in the namespace `FengWangKac.Boltzmann`. The particle generator divides by $N-1$. The surface measure has mass $4\pi$. A rate includes the angular density against this surface measure.

The [list of open results](../README.md#boltzmann-results-still-open-in-lean) distinguishes the continuum inputs from the conclusions derived in Lean. See [continuation beyond the critical line](BoltzmannContinuation.md) for the extended global range, the exact entropy balance for viscosity limits, partial regularity, uniform estimates through a possible first singularity and the global [two-particle criterion](BoltzmannContinuation.md#the-two-particle-criterion-for-all-times).

## Collisions and reversal

Write $u=(v+w)/2$, $z=v-w$, $r=|z|$. The [collision map](../FengWangKac/BoltzmannCollision.lean) sends $(v,w)$ to $(u+r\sigma/2,u-r\sigma/2)$. It fixes equal velocities and preserves momentum and energy. The [direction identities](../FengWangKac/BoltzmannDirection.lean) show that reversing a collision preserves the scattering cosine.

[Polar disintegration](../FengWangKac/BoltzmannPolar.lean) gives $dv\,dw=du\,r^2dr\,de$. In these coordinates the [involution](../FengWangKac/BoltzmannReversal.lean) interchanges $e$ and $\sigma$. It is measure preserving, even with the convention on the diagonal. [Orthogonal invariance](../FengWangKac/BoltzmannSphere.lean) yields independence of the polar axis. [Rate](../FengWangKac/BoltzmannRate.lean) allows any nonnegative measurable weight invariant under reversal and simultaneous exchange of labels. These statements do not require a finite angular integral.

[Separating two coordinates](../FengWangKac/BoltzmannLabels.lean) gives a volume-preserving equivalence for every pair of distinct labels, including $N=2$. [Configuration updates](../FengWangKac/BoltzmannConfiguration.lean) commute with relabeling and preserve the joint momentum and energy. [Particle reversal](../FengWangKac/BoltzmannParticleReversal.lean) changes just the two velocities and the angular parameter.

## Finite total frequencies

[Jump](../FengWangKac/BoltzmannJump.lean) uses the same involution argument for one pair and for a full configuration. Boundedness means a uniform bound on the integral of the rate over the sphere. [Mass conservation](../FengWangKac/BoltzmannJumpIntegral.lean) and [duality](../FengWangKac/BoltzmannJumpTest.lean) hold for integrable densities and bounded measurable tests.

* [Q_weak](../FengWangKac/BoltzmannOperator.lean) derives the symmetric weak form of the homogeneous collision operator with the factor $1/2$.
* [The particle generator](../FengWangKac/BoltzmannMaster.lean) sums over unordered pairs. It is permutation equivariant and kills functions of the invariants. [Particle duality](../FengWangKac/BoltzmannMasterTest.lean) moves it to the test.
* [Tensor factorization](../FengWangKac/BoltzmannTensor.lean) integrates out the untouched labels. By [counting partners](../FengWangKac/BoltzmannPairs.lean), [first_hierarchy](../FengWangKac/BoltzmannHierarchy.lean) proves, for every $N\ge 2$ and every label $i$,

$$
\int\varphi(v_i)\mathcal L_N f^{\otimes N}(V)\,dV
=\int\varphi(v)Q(f,f)(v)\,dv.
$$

## Singular rates

[Angular](../FengWangKac/BoltzmannAngular.lean) uses $0<\beta_2=\int(1-(e\cdot\sigma)^2)b(e\cdot\sigma)\,d\sigma<\infty$. The folded density is supported on scattering cosines in $[0,1)$. The [cutoffs](../FengWangKac/BoltzmannCutoff.lean) keep $\theta\ge\varepsilon$ and also $r\ge\varepsilon$ when $\gamma<0$. For each collision the truncated weights increase to the full rate. The [frequency bound](../FengWangKac/BoltzmannFrequency.lean) for $\gamma\le0$ and $0<\varepsilon\le\pi/2$ is $\varepsilon^\gamma\beta_2/\sin^2\varepsilon$. For Maxwell molecules satisfying Grad's cutoff the full angular mass already bounds the frequency.

## The particle limit in Section 2

[particle_limit](../FengWangKac/BoltzmannParticleLimit.lean) constructs the weak solution and a single family of approximations for every $N\ge 2$, $-3<\gamma\le 0$, folded angular density and probability density $0\le f_0(v)\le C\exp(-a|v|^2)$ almost everywhere, with $C,a>0$. The conclusion includes

$$
\lim_{\varepsilon\downarrow 0}\int |F_{N,\varepsilon}(t)-F_N(t)|\,dV=0
\qquad(t\ge 0).
$$

Each [particle law](../FengWangKac/BoltzmannParticleLaw.lean) has mass one, remains exchangeable, has the original joint distribution of total momentum and energy, and obeys the same product Gaussian bound. The initial condition is an equality almost everywhere. The [weak equation](../FengWangKac/BoltzmannWeakLimit.lean) includes spatial integrability and time integrability for every twice continuously differentiable compactly supported test. The solution is selected by cutoff removal. The proposition makes no uniqueness claim for arbitrary non-cutoff weak solutions.

### Construction

1. The Hilbert space here is ordinary $L^2(dV)$. The Gaussian bound puts the initial density in this space. The [collision difference](../FengWangKac/BoltzmannDifference.lean) is a bounded operator $D$ into the space of events weighted by the rate. A single [jump form](../FengWangKac/BoltzmannJumpForm.lean) has operator $D^*D/2$. Summing over unordered pairs gives the [particle form](../FengWangKac/BoltzmannPairForm.lean). [Duality](../FengWangKac/BoltzmannParticleDuality.lean) identifies its negative with the generator on square-integrable tests.
2. For increasing forms, the [implicit minimizers](../FengWangKac/BoltzmannResolvent.lean) converge strongly by comparison of minimum values. For $R_h=(I+hA)^{-1}$, the [uniform approximation](../FengWangKac/BoltzmannFlowApproximation.lean) gives
   $$
   \left\|e^{-tA}x-R_{t/m^2}^{m^2}R_{t/m}x\right\|
      \le 2\|x\|/\sqrt m.
   $$
   This yields [strong convergence of flows](../FengWangKac/BoltzmannFlowLimit.lean) at each fixed time. The [cutoff application](../FengWangKac/BoltzmannCutoffFlow.lean) takes the full limit over positive real radii.
3. [Positivity](../FengWangKac/BoltzmannPositive.lean) follows by testing the variational inequality with the absolute value of the minimizer. [Conservation](../FengWangKac/BoltzmannConservation.lean) uses invariant tests on bounded subsets of momentum and energy. [Exchangeability](../FengWangKac/BoltzmannSymmetry.lean) follows by relabeling. The [product Gaussian](../FengWangKac/BoltzmannGaussian.lean) has zero energy for every form. This gives a common integrable envelope, hence [strong convergence in $L^1$](../FengWangKac/BoltzmannEnvelope.lean).
4. [Axial reflection](../FengWangKac/BoltzmannReflection.lean) pairs opposite azimuths at a fixed scattering angle. For each pair of particles, the [sum of the two increments](../FengWangKac/BoltzmannDeflection.lean) is bounded by $C_\Phi(r+r^2)(1-\cos\theta)$. The [generator limit](../FengWangKac/BoltzmannAngularLimit.lean) therefore needs only the second angular moment. The [kinetic bound](../FengWangKac/BoltzmannKinetic.lean) uses local integrability of $|z|^{-2}$ in three dimensions. It lifts to [the whole product](../FengWangKac/BoltzmannPairMajorant.lean) and permits [passage to the limit](../FengWangKac/BoltzmannTestLimit.lean) with both the generator and density varying.

## Entropy production in Section 2.2

For $P=f\otimes f$, let $K_W$ be the angular integral of $W(P'/P-1)$. The [one-label projection](../FengWangKac/BoltzmannCenter.lean) satisfies $k_W f = Q_W(f,f)$. If the pair increment is integrable against the collision law, [both projections](../FengWangKac/BoltzmannCancellation.lean) of $K_W^\circ(v,w)=K_W(v,w)-k_W(v)-k_W(w)$ vanish almost everywhere. A bounded total frequency suffices.

The [extended cost](../FengWangKac/BoltzmannEntropyCost.lean) is the supremum of $tx-(e^t-1)y$ over real $t$, with the result in the extended nonnegative reals. It takes value $y$ at $(0,y)$ and $+\infty$ at $(x,0)$ for $x>0$. [Finite cost](../FengWangKac/BoltzmannExtendedCost.lean) forces almost every collision starting at positive density to end at positive density. This condition matters because the real logarithm in Lean has a finite default at zero.

For $N\ge 2$, a positive reference density, exchangeability and the [finite integral conditions](../FengWangKac/BoltzmannEntropySum.lean), [entropy_identity](../FengWangKac/BoltzmannEntropyIdentity.lean) gives

$$
\mathcal J_W(F,f)=-\mathcal D_W(F,f)+\frac1N\int F S_N(K_W^\circ)\,dV .
$$

The proof uses [collision reversal](../FengWangKac/BoltzmannJumpEntropy.lean) and [tensor cancellation](../FengWangKac/BoltzmannPairEntropy.lean). The finite functionals are [linear in the rate](../FengWangKac/BoltzmannEntropyLinear.lean). [Nonnegative linear combinations](../FengWangKac/BoltzmannLinearLaw.lean) also preserve the finite domain and give the same rule for extended dissipation, even at infinity.

### The moving reference

On a [bounded invariant region](../FengWangKac/BoltzmannSector.lean), including each total energy sublevel, the cutoff evolution preserves lower and upper bounds there and vanishes outside. Its total mass is constant. With $G_t=f_t^{\otimes N}$ and $H(t)=D(F_t\mid G_t)/N$, [entropy_derivative](../FengWangKac/BoltzmannEntropyTime.lean) gives

$$
H'(t)=\mathcal J_W(F_t,f_t)+\int F_{t,1}(v)
  \left(k_W(t,v)-\frac{\partial_t f_t(v)}{f_t(v)}\right)\,dv .
$$

* [TimeReference](../FengWangKac/BoltzmannTimeAC.lean) expresses absolute continuity by an integral representation. The density, its reciprocal and its time derivative only need uniform bounds on the compact time interval and the relevant velocity ball. Joint measurability and positivity of the reference are explicit.
* [Rational difference quotients](../FengWangKac/BoltzmannRationalDerivative.lean) and [Fubini](../FengWangKac/BoltzmannTimeFubini.lean) give a common full-measure set of times. The [almost-everywhere identity](../FengWangKac/BoltzmannEntropyAE.lean) uses the strong derivative of the particle flow in $L^2$.
* [Logarithm estimates](../FengWangKac/BoltzmannLogDistance.lean) give [Lipschitz continuity of entropy](../FengWangKac/BoltzmannEntropyLipschitz.lean). [Integration by translation](../FengWangKac/BoltzmannIntegralAE.lean) yields the [integrated balance](../FengWangKac/BoltzmannEntropyBalance.lean) on every subinterval, including the initial endpoint. For a reference evolving with the same kernel, the correction vanishes.

## Bounded collision frequencies in Section 3

Let $F$ be exchangeable with $H=D(F\mid f^{\otimes N})/N<\infty$, where $c e^{-A|v|^2}\le f(v)\le C e^{-a|v|^2}$. Assume that the angular integral of $W$ is at most $L$ and the integral of $F_1(v)f(w)P'/P$ against the collision law is finite. For $0<\lambda\le 1/2$, $\lambda<a/A$ and $\kappa=\lambda/(1-\lambda)$, [bounded_frequency](../FengWangKac/BoltzmannBoundedFrequency.lean) proves

$$
\mathcal J_W(F,f)\le C_\lambda L(H+N^{-\kappa}).
$$

The [constant](../FengWangKac/BoltzmannBoundedProduction.lean) depends only on $\lambda$ and the Gaussian bounds. The [gain condition](../FengWangKac/BoltzmannMixedProjection.lean) is equivalent to integrability of the projected term. It [holds automatically](../FengWangKac/BoltzmannSupportedGain.lean) if the total energy is bounded on the support. With $A_W=\int WP'\,d\sigma$ and $M(W)=\|A_W/\sqrt P\|_2<\infty$, [root_frequency](../FengWangKac/BoltzmannBoundedFrequency.lean) gives the additional bound

$$
\mathcal J_W(F,f)\le 6LH+(L+M(W))\sqrt{6H/N}
$$

for arbitrary positive Gaussian exponents.

### Conditional averaging and fractional powers

1. The [conditional chain rule](../FengWangKac/BoltzmannConditionalChain.lean) averages over prefixes of lengths $0\le j<\lfloor N/2\rfloor$. For the next pair with conditional density $q$ and marginal $g$, the averages of $D(q\mid g\otimes g)$, $D(q\mid P)$ and $D(g\mid f)$ are at most $6H/N$, $4H$ and $2H$. The [marginal likelihoods](../FengWangKac/BoltzmannProfile.lean) are constructed from the exchangeable density.
2. [Log-sum](../FengWangKac/BoltzmannLogProjection.lean) integrates out the unused labels. The [conditional trials](../FengWangKac/BoltzmannConditionalProduction.lean) average to twice the production. For each prefix the [pair inequality](../FengWangKac/BoltzmannPairTrial.lean) tests the projected expression against any integrable majorant. This permits a pointwise choice of the marginal likelihoods for each conditional law.
3. [Collision reversal](../FengWangKac/BoltzmannPowerReversal.lean) transfers the fractional power to the incoming pair. [Averaging](../FengWangKac/BoltzmannFractionalProduction.lean) gives a bound in terms of an $L^{1/(1-\lambda)}(P)$ norm of $A_W/P$. [Two Gaussian envelopes](../FengWangKac/BoltzmannTwoGaussians.lean) give the required moment for $\lambda<a/A$. [Young's inequality](../FengWangKac/BoltzmannPenalty.lean) produces the exponent $\kappa$.

### The extended logarithmic term

The [Gibbs inequality](../FengWangKac/BoltzmannGibbs.lean) gives [finite kinetic energy](../FengWangKac/BoltzmannEnergyGibbs.lean) and hence [integrability of the positive part](../FengWangKac/BoltzmannLogPositive.lean). The [negative part](../FengWangKac/BoltzmannLogLoss.lean) includes infinite loss when a jump goes from positive density to zero. The [extended production](../FengWangKac/BoltzmannExtendedProduction.lean) sums the signed extended integrals over unordered pairs. It equals the real production on its finite domain and takes value $-\infty$ otherwise, provided the projected term is integrable.

### Dynamics and cutoff Maxwell molecules

[cutoff_maxwell](../FengWangKac/BoltzmannCutoffMaxwell.lean) constructs the particle solution. [CutoffSolution.maxwell_rate](../FengWangKac/BoltzmannMaxwellRate.lean) gives, for every solution in that class and $0\le t\le T$,

$$
H_N(t)\le N^{-\kappa}\left(e^{C_\lambda\|b\|_1t}-1\right).
$$

The class requires a product Gaussian upper bound and the weak differential equation against all square-integrable tests. The [uniqueness proof](../FengWangKac/BoltzmannCutoffUnique.lean) first proves strong continuity from [scalar derivative bounds](../FengWangKac/BoltzmannWeakLinear.lean). The two solutions may have different Gaussian envelopes. The [reference equation](../FengWangKac/BoltzmannCutoffReference.lean) is the time-integrated Boltzmann equation for almost every velocity with a jointly measurable probability density and uniform two-sided Gaussian bounds. The solution of this continuum equation is an input to the corollary.

The same proof works for every reversible rate of uniformly bounded frequency $L$, with $L$ replacing $\|b\|_1$. The [pointwise estimate on the collision operator](../FengWangKac/BoltzmannGaussianOperator.lean) supplies local derivative bounds for the reference. The [integrated inequality on sectors](../FengWangKac/BoltzmannSectorRate.lean) has a constant independent of the energy level. [Conditioning](../FengWangKac/BoltzmannCondition.lean) costs $-N^{-1}\log p$ in initial entropy when the retained mass is $p$. As the sets [exhaust the space](../FengWangKac/BoltzmannExhaustion.lean), $p\to1$ and the conditioned data converge in $L^2$. The [strong limit theorem](../FengWangKac/BoltzmannStrongEntropy.lean) uses Fatou's lemma for the nonnegative entropy cost. It proves both finiteness and the [claimed upper bound](../FengWangKac/BoltzmannPortionRate.lean) at the limit.

## Cutoff hard potentials

[cutoff_hard_potential](../FengWangKac/BoltzmannHardPotential.lean) constructs the particle law and proves the finite-time estimate of Section 4 for $0<\gamma\le1$. For $N\ge2$, $0\le t\le T$, $0<\lambda\le1/2$ and $\lambda<a/A$, it gives

$$
H_N(t)\le D N^{-\lambda/(1-\lambda)}
\exp\!\left(Dt(\log N)^{\gamma/2}\right).
$$

The explicit [constant](../FengWangKac/BoltzmannHardLow.lean) depends on the angular kernel, $\gamma$, $\lambda$ and the four uniform Gaussian bounds. The angular mass may be any finite positive value. The continuum input is a jointly measurable solution of the time-integrated Boltzmann equation with those bounds. The [operator estimate](../FengWangKac/BoltzmannHardOperator.lean) absorbs the unbounded speed factor by halving the Gaussian decay exponent.

### Particle solution and localization

[LocalSolution](../FengWangKac/BoltzmannLocalSolution.lean) uses square-integrable tests restricted to each energy sublevel. The [construction and uniqueness theorem](../FengWangKac/BoltzmannLocalUnique.lean) gives $L^1$ convergence of the flows with capped pair energy. [Stability](../FengWangKac/BoltzmannSectorEvolution.lean) identifies the restricted solution exactly once the cap exceeds the energy accessible to the sector. The estimate in [LocalSolution.hard_rate](../FengWangKac/BoltzmannHardPotential.lean) applies to every solution in this class, including solutions with a different Gaussian envelope.

The sublevel used for [localization](../FengWangKac/BoltzmannLocalization.lean) is $N+\sum_i|v_i|^2\le KN$, with $K$ fixed by the initial Gaussian upper bound. The [Gaussian envelope and entropy tail](../FengWangKac/BoltzmannEntropyTail.lean) control the error by a constant times $e^{-2N}$. The [conditioned product](../FengWangKac/BoltzmannLowLaw.lean) keeps at least half of the original mass before renormalization.

### The logarithmic correction

For $x_i=|v_i|^2$ the empirical means $B_R,T_R,P_R$ use the functions
$x\mathbf1_{x>R^2/2}$, $x^{1+\gamma/2}\mathbf1_{x\ge2R^2}$ and $x\log^+(x/R^2)$ respectively.
The [Gibbs estimate](../FengWangKac/BoltzmannWindowEstimate.lean) controls $\mathbb E B_R$ by $4/a$ times the sum of the entropy and a Gaussian tail. The [initial correction](../FengWangKac/BoltzmannInitialCorrection.lean) also has an exponentially small bound.

The [Povzner inequality](../FengWangKac/BoltzmannPovzner.lean) on the sector holds for every $R\ge1$,

$$
\mathcal L_N P_R\le -(\beta_2/32)\,T_R+C_K R^\gamma B_R .
$$

The proof uses [energy splitting](../FengWangKac/BoltzmannPovznerScalar.lean), the [outgoing energy product](../FengWangKac/BoltzmannPovznerGeometry.lean), and the [negative angular drift](../FengWangKac/BoltzmannPovznerAngular.lean) for very unequal energies. For comparable energies a [partner weight](../FengWangKac/BoltzmannPovznerBudget.lean) allows direct summation using the conserved energy.

The [kernel split](../FengWangKac/BoltzmannHardSplit.lean) applies the bounded-frequency estimate below pair energy $2R^2$. Above this level [reversibility](../FengWangKac/BoltzmannParticleLog.lean) removes a nonpositive logarithmic integral and the [particle term](../FengWangKac/BoltzmannHighParticle.lean) costs at most a constant times $\mathbb E(T_R+R^\gamma B_R)$. The [marginal error](../FengWangKac/BoltzmannHighMarginal.lean) uses only the loss term. The [fixed correction weight](../FengWangKac/BoltzmannCorrection.lean) cancels the coefficient of $\mathbb E T_R$. The [integrated balance and Grönwall argument](../FengWangKac/BoltzmannCorrectedBalance.lean) apply to the corrected entropy, including at the initial time. Finally, the [choice of radius](../FengWangKac/BoltzmannHardRadius.lean) $R^2=((\log 2)^{-1}+8/a)\log N$ controls both errors for every $N\ge2$.

## Uniform rates for hard spheres

[hard_sphere_rates](../FengWangKac/BoltzmannSphereTheorem.lean) combines the construction, uniqueness, finite-time and uniform estimates with the marginal bounds. The [full-sphere angular density](../FengWangKac/BoltzmannHardSphereKernel.lean) is $1/(4\pi)$ and its second angular moment is $2/3$. For a choice of $\lambda$ as above, the [rate statement](../FengWangKac/BoltzmannUniformHard.lean) gives

$$
H_N(t)\le K N^{-\kappa}e^{Kt\sqrt{\log N}},
\qquad \sup_{t\ge0} H_N(t)\le P e^{-r\sqrt{\log N}}.
$$

The constants precede the quantifier over $N$. [hard_spheres](../FengWangKac/BoltzmannHardSpheres.lean) permits any valid uniform two-sided bounds and the corresponding $\lambda$. [SphereEvolution.rates](../FengWangKac/BoltzmannHardSpheres.lean) proves that some positive power works from the initial and late-time estimates. The [power corollaries](../FengWangKac/BoltzmannSpherePower.lean) give $C_{T,\eta}N^{-\kappa+\eta}$ for every $\eta>0$ and allow $\kappa=1$ when $a/A>1/2$. The [marginal estimates](../FengWangKac/BoltzmannSphereMarginal.lean) hold for every $1\le k\le N$.

### Construction from the initial Gaussian bounds

[HSE.rates](../FengWangKac/BoltzmannHSERates.lean) assumes a measurable probability density $f_0$ between strictly positive Gaussian envelopes. It constructs the reference evolution, proves the rates above for some $\kappa>0$ and gives the estimates for every admissible choice of the exponent using the resulting uniform envelopes. The construction has three steps.

1. On a short interval a [time-dependent Gaussian bound](../FengWangKac/BoltzmannHSECone.lean) controls the loss of one power of velocity in the collision operator. The [Picard equation](../FengWangKac/BoltzmannHSEPicard.lean) gives a nonnegative fixed point. [Positivity and control of the clipping](../FengWangKac/BoltzmannHSEPositive.lean) yield a [conservative solution](../FengWangKac/BoltzmannHSELocal.lean) with lifetime determined by the upper Gaussian alone.
2. A [polynomial approximation](../FengWangKac/BoltzmannHSUWeights.lean) of the exponential weight and a [Povzner estimate](../FengWangKac/BoltzmannHSUPovzner.lean) give a [uniform Gaussian moment](../FengWangKac/BoltzmannHSUMoment.lean). [Entropy control](../FengWangKac/BoltzmannHSETight.lean) limits the mass at high densities. Splitting the angles into [sectors](../FengWangKac/BoltzmannHSUSector.lean) bounds the [gain](../FengWangKac/BoltzmannHSUTail.lean) by a multiple of $1+|v|$ times an affine function of the weighted supremum. Its slope can be made arbitrarily small. The [lower bound on the collision frequency](../FengWangKac/BoltzmannHSULoss.lean) then gives the [pointwise Gaussian upper estimate](../FengWangKac/BoltzmannHSUUpper.lean). [Restart and uniqueness](../FengWangKac/BoltzmannHSEGlobal.lean) give a global evolution.
3. A [two-collision estimate](../FengWangKac/BoltzmannHSLHits.lean) gives a lower bound proportional to the volume of small balls. [Lebesgue differentiation](../FengWangKac/BoltzmannHSLCore.lean) and [integrated gain comparison](../FengWangKac/BoltzmannHSLSeed.lean) produce a uniform positive level on a velocity ball. [Iteration on expanding balls](../FengWangKac/BoltzmannHSLStages.lean) yields a [Gaussian lower bound for every $t\ge1$](../FengWangKac/BoltzmannHSLGaussian.lean). Together with survival of the initial lower envelope this gives [two uniform bounds and exponential relaxation](../FengWangKac/BoltzmannHSEContinuum.lean).

[HSU.rates_any](../FengWangKac/BoltzmannHSUUnique.lean) applies to every measurable conservative mild evolution satisfying the initial Gaussian bounds. A [positive-part comparison with a truncated quadratic weight](../FengWangKac/BoltzmannHSUControl.lean) gives uniqueness using only the energy bound on the competing evolution. Agreement holds at every nonnegative time outside a single null set of velocities.

### Continuum inputs

[SphereEvolution.gaussian_rates](../FengWangKac/BoltzmannSphereContinuum.lean) starts with a measurable nonnegative evolution satisfying the integrated equation, unit mass and a uniform energy bound. Its [Gaussian hypotheses](../FengWangKac/BoltzmannSphereBounds.lean) are an initial lower bound, an upper bound at all times and a lower bound for $t\ge1$. The two lower exponents may differ. The construction below supplies all these inputs.

[hard_spheres_from_gaussians](../FengWangKac/BoltzmannSphereGaussianRates.lean) accepts any uniform pair of almost-everywhere bounds and the integrated equation for a measurable probability density. Both entry points derive exponential relaxation within the proof. Neither requires an external convergence theorem or a prescribed limiting Maxwellian.

The [loss bound](../FengWangKac/BoltzmannSphereLoss.lean) is $\|v\|+\sqrt E$ for energy at most $E$. [Backward Grönwall](../FengWangKac/BoltzmannSurvival.lean) propagates the initial lower bound to time one. The Gaussian estimates may hold almost everywhere with a different exceptional set at each time. The [velocity slice argument](../FengWangKac/BoltzmannVelocitySlices.lean) gives continuity in time for almost every velocity. The [pointwise representative](../FengWangKac/BoltzmannCurveAE.lean) satisfies the same [collision equation](../FengWangKac/BoltzmannCollisionCongr.lean) and preserves the [initial law and entropy rates](../FengWangKac/BoltzmannRepresentative.lean).

### Exponential relaxation for hard spheres

Let $g$ be the [Maxwellian](../FengWangKac/BoltzmannSphereMaxwellian.lean) with the initial mass, momentum and energy. Write $P=f(v)f(w)$ and $P'=f(v')f(w')$. With surface measure of mass $4\pi$, define

$$
\mathcal D(f)=\int |v-w|(P'-P)(\log P'-\log P)\,d\sigma\,dw\,dv .
$$

[HardRelaxation.coercivity](../FengWangKac/BoltzmannCoerciveTheorem.lean) gives
$\int(f-g)(\log f-\log g)\,dv\le K\mathcal D(f)$ for measurable densities with matching moments and common two-sided Gaussian bounds. There is no closeness condition on the Gaussian exponents.

1. A [tail estimate](../FengWangKac/BoltzmannCoerciveReduction.lean) reduces the problem to a ball of fixed radius. If the inequality fails, normalize the logarithmic differences so that the scaled symmetric entropy is one and the scaled productions are summable.
2. [Local approximation](../FengWangKac/BoltzmannCoerciveEstimate.lean) and [compactness](../FengWangKac/BoltzmannCoerciveAscoli.lean) give a subsequence converging [locally in square mean](../FengWangKac/BoltzmannCoerciveConvergence.lean) to a [collision invariant](../FengWangKac/BoltzmannCoerciveLimit.lean). The moment equalities give [orthogonality](../FengWangKac/BoltzmannCoerciveOrthogonality.lean) to this invariant. The [truncation argument](../FengWangKac/BoltzmannCoerciveContradiction.lean) contradicts the normalization.
3. [Quadratic tests](../FengWangKac/BoltzmannSphereMoments.lean) propagate the moments. The [entropy balance](../FengWangKac/BoltzmannSphereBalance.lean) gives

$$
H(f_t\mid g)=H(f_0\mid g)-\frac{1}{16\pi}\int_0^t\mathcal D(f_s)\,ds .
$$

[Exponential decay](../FengWangKac/BoltzmannSphereCoerciveDecay.lean) follows with rate $1/(16\pi K)$ in relative entropy and half that rate in $L^1$ by Pinsker's inequality. [HardRelaxation.limit_ae](../FengWangKac/BoltzmannSphereLimitAE.lean) transfers the result to the original almost-everywhere representatives.

### Transfer to late times

[Equilibrium balance](../FengWangKac/BoltzmannSectorContraction.lean) for unnormalized restrictions and [exhaustion](../FengWangKac/BoltzmannContraction.lean) give monotonicity of the full particle entropy relative to the equilibrium product. The [change of reference](../FengWangKac/BoltzmannTransfer.lean) uses the Rényi interpolation estimate from the Landau project. Its error is proportional to the square root of the one-particle $L^1$ distance. Applying it twice gives a [comparison for all later times](../FengWangKac/BoltzmannRelaxation.lean). The [switch time](../FengWangKac/BoltzmannSwitchTime.lean) is $\kappa\sqrt{\log N}/(2K)$.

## Localized exponential estimates

In Section 5, [localized_linear](../FengWangKac/BoltzmannLocalizedLinear.lean) and [localized_quadratic](../FengWangKac/BoltzmannLocalizedQuadratic.lean) work for an arbitrary probability measure. The sample size $n$ may range from zero to $N$. The normalizations stay at $N$ and $N-1$, respectively. Under the hypotheses of the localization lemma, write $a=1/(32(1+A))$. The proofs give the explicit estimates

$$
\begin{aligned}
\mathbb E\left[1_G \exp\left(\frac aN\left|\sum_i l(X_i)\right|^2\right)\right]&\le 2e^{3/2},\\
\mathbb E\left[1_G \exp\left(\frac a{64}|S(X)|\right)\right]&\le 4e^{1/2}+2e^{5/2}.
\end{aligned}
$$

### Why the conditional variance can grow

The row and pool conditions do not imply a constant upper bound for the conditional mixed variance at every $x\in G$. In [TwoPoint.obstruction](../FengWangKac/BoltzmannVarianceObstruction.lean), take two equiprobable points, a sign $h$ distinguishing them, and $L(v,w)=h(v)h(w)$. Use $G$ equal to the whole space and $n=N$. The row and pool bounds hold with $A=4$. At the configuration with all signs positive the normalized mixed sum is exactly $\sum_j h(Y_j)$, with variance $N$.

### Proof with a random variance bound

Keep the row energy $V(x)=\|\sum_i L(x_i,\cdot)\|_{L^2(\mu)}^2$. [Orthogonality](../FengWangKac/BoltzmannRowVariance.lean) gives $\mathbb E V\le nA$. The same exchange argument as for the linear estimate works in the Hilbert space $L^2(\mu)$. The [signed square estimate](../FengWangKac/BoltzmannSignIntegrated.lean) and [row comparison](../FengWangKac/BoltzmannRowExponential.lean) give $\mathbb E[1_G\exp(aV/N)]\le 2e^{3/2}$, with exceptional rows removed on a null set.

Write $\widetilde S$ for the [sum of the double differences](../FengWangKac/BoltzmannDoubleStat.lean). By [pair orthogonality](../FengWangKac/BoltzmannPairCovariance.lean) and the [mixed sum estimate](../FengWangKac/BoltzmannMixedVariance.lean),

$$
\mathbb E_Y|\widetilde S(x,Y)-S(x)|^2
\le\frac{2}{(N-1)^2}\left(n^2 A+2(nV(x)+AN)\right)
\le K(x)=32(1+A+V(x)/N).
$$

For almost every $x\in G$ the independent copy belongs to $G$ and the discrepancy is at most $2\sqrt{K(x)}$ with joint probability at least $1/2$. For $t=a/32$, this bounds the integral of $\exp(t|S|-2t\sqrt K)$ on $G$ by twice the integral of $\exp(t|\widetilde S|)$ on $G\times G$. The [four pooled arrays](../FengWangKac/BoltzmannPool.lean) control the latter integral by [exchange averaging](../FengWangKac/BoltzmannExchangeAverage.lean) and the [quadratic sign bound](../FengWangKac/BoltzmannSignQuadratic.lean). Finally $2t\sqrt K\le 1+aV/N$. Splitting according to whether $t|S|/2\le 2t\sqrt K$ [recovers the asserted estimate](../FengWangKac/BoltzmannDiscountedPairs.lean) with the original hypotheses.

## Additive exponential estimate

[additive](../FengWangKac/BoltzmannAdditive.lean) assumes that the symmetric measurable kernel $L$ is centered almost everywhere, $|L(v,w)|\le U(v)+U(w)$, $U\ge0$, and $\int e^{aU}\,d\mu\le A$ for $a>0$. Put $D=32A/a^2$. For every $N\ge2$ it gives

$$
\mathbb E e^{c|S_N(L)|}\le 2e^{1/2},\qquad
c=\min\left\{\frac a{16},\frac1{64(1+A/a+D)}\right\}.
$$

The proof begins with the [exact conditional mean](../FengWangKac/BoltzmannPairMean.lean) of the double difference and Jensen's inequality. Independent exchanges of the two samples give a quadratic polynomial in independent signs. The [character comparison](../FengWangKac/BoltzmannSignDomination.lean) follows by expanding one factor at a time using $e^{t\chi}=\cosh t+\chi\sinh t$ for $\chi=\pm1$. This bounds either signed exponential moment by the moment obtained from a nonnegative coefficient majorant.

Here the majorant is [additive in the two labels](../FengWangKac/BoltzmannAdditiveSwap.lean). Its quadratic form factors into the product of the sum of signs and a weighted sum of signs. Conditional on the signs, [one exponential moment](../FengWangKac/BoltzmannTilt.lean) gives $\log\int e^{sU}\,d\mu\le s\int U\,d\mu+Ds^2$ for $|s|\le a/2$. Multiplying over the [independent coordinates and copies](../FengWangKac/BoltzmannProductTilt.lean) leaves an exponential of the squared sum of signs. The [choice of scale](../FengWangKac/BoltzmannAdditiveScale.lean) makes its average at most $e^{1/2}$.

## Multiplicative entropy estimate

[multiplicative](../FengWangKac/BoltzmannMultiplicative.lean) gives integrability and the bound

$$
\mathbb E_F |S_N(L)| \le C(p,A)\left(1+D(F\mid\mu^{\otimes N})\right).
$$

It uses Mathlib's `InformationTheory.klDiv` for an arbitrary particle law $F$. The [joint moment hypothesis](../FengWangKac/BoltzmannJointWeight.lean) requires $\mathbb E_F\prod_{i\in I}g(X_i)^p\le A^{|I|}$ for every subset of distinct labels. The remaining hypotheses are $p>2$, $g\ge1$, $\int g^p\,d\mu\le A$, centering, symmetry of $L$ and $|L|\le g\otimes g$. The particle law may have dependent coordinates and need not be exchangeable. The finite-entropy statement uses [localized Gibbs](../FengWangKac/BoltzmannMeasureGibbs.lean). Its companion `multiplicative_extended` includes infinite entropy.

### Truncation under the correlated law

Choose $T=N^{1/(2(p-1))}$, let $u=g1_{\{g\le T\}}$, $w=g-u$, $B=\sum_i w(X_i)$ and $G=\{\sum_i u(X_i)^2\le 4AN\}$. The [cost estimates](../FengWangKac/BoltzmannTruncationCost.lean) use

$$
\mathbb E_F B^2/N\le A+A^2,\qquad
F(G^c)\le e^{-N/T^2},\qquad
\mu^{\otimes N}(G)\ge 3/4.
$$

The [tail estimate](../FengWangKac/BoltzmannRegionTail.lean) follows by multiplying $e^{u^2/(2T^2)}\le 1+g^p/T^2$ over all labels and [expanding the product](../FengWangKac/BoltzmannJointProduct.lean). Since $N/T^2=N^{1-1/(p-1)}$, even $N^2F(G^c)$ is controlled for every $N\ge2$.

### Restoring cancellation and handling mixed pairs

After a [null-set modification](../FengWangKac/BoltzmannEveryRow.lean), split the kernel into its small square, large square and the two mixed rectangles. Work with the original one-site measure throughout. For the small square, [the one-site projection and its mean](../FengWangKac/BoltzmannProjectionBound.lean) are bounded in absolute value by $Au(x)/\sqrt N$ and $A^2/N$, respectively. The [recentered kernel](../FengWangKac/BoltzmannRecenter.lean) has product envelope $(u+A)\otimes(u+A)$. Localized quadratic and linear estimates [control the retained square](../FengWangKac/BoltzmannSmallCost.lean). The large square costs at most $2B^2/N$.

For the mixed rectangles, [split the labels across a cut](../FengWangKac/BoltzmannCrossIdentity.lean). Fix the labels on one side. The centered sum on the other side, divided by one plus the large-coordinate mass on the fixed side, satisfies the [conditional linear estimate](../FengWangKac/BoltzmannConditionalLinear.lean). [Young's inequality](../FengWangKac/BoltzmannCrossYoung.lean) and the preceding costs give a bound uniform in the cut. [Averaging over all cuts](../FengWangKac/BoltzmannAllCuts.lean) recovers every ordered mixed pair with weight $1/4$. The [combined estimate](../FengWangKac/BoltzmannMultiplicativeCost.lean) is affine in the total relative entropy.

## Maxwell particle moments

[maxwell_particle_moments](../FengWangKac/BoltzmannMaxwellMoments.lean) applies to a positive initial density with two Gaussian envelopes and
$\int e^{v\cdot\xi} f_0(v)\,dv \le e^{B|\xi|^2/2}$.
For every $N\ge 2$, $t\ge 0$, subset $I$ and $\lambda>0$ with $2B\lambda<1$, both the angular cutoff laws and their limit satisfy

$$
\mathbb E e^{\Xi\cdot V(t)} \le e^{B|\Xi|^2/2},
\qquad
\mathbb E \exp\left(\lambda\sum_{i\in I}|V_i(t)|^2\right)
\le (1-2B\lambda)^{-3|I|/2}.
$$

The [axis exchange](../FengWangKac/BoltzmannMaxwellPairDual.lean) works for real and complex tests, including zero relative velocities. It implies [generator duality](../FengWangKac/BoltzmannMaxwellMasterDual.lean) for the particle system. On bounded energy regions the [dual evolution](../FengWangKac/BoltzmannLaplacePropagation.lean) obeys a maximum principle on each sphere of dual configurations. The proof only uses a common bound on that sphere and time regularity for each fixed test.

The [normalized restriction](../FengWangKac/BoltzmannPortionLaplace.lean) costs the reciprocal of the retained mass. This factor tends to one. [Fatou's lemma](../FengWangKac/BoltzmannTransformLimit.lean) along a subsequence of the strong limit removes first the energy restriction and then the angular cutoff. [Gaussian averaging](../FengWangKac/BoltzmannJointLaplace.lean) over the coordinates in $I$ gives the second inequality, including integrability.

When $B=a+\tau$ and $0\le\tau<a/2$, the [choice of parameters](../FengWangKac/BoltzmannMaxwellParameters.lean) gives $B'>B$, $\delta>1/(2a)-1/(2B')$ and $p>2$ with $2Bp\delta<1$. The [weight](../FengWangKac/BoltzmannMaxwellWeight.lean) $g(v)=e^{\delta |v|^2}$ then satisfies the joint moment hypothesis of the multiplicative entropy estimate. Its one-site hypothesis holds for any law with the same Laplace bound.

## Maxwell molecules with angular cutoff

[maxwell_continuum](../FengWangKac/BoltzmannWildDensity.lean) constructs a solution for every probability measure $\nu_0$ with Laplace bound $\exp(\tau|\xi|^2/2)$, every $a>0$ and $\tau\ge0$. The input density is $M_a*\nu_0$. The conclusion includes the integral equation in velocity space on every finite interval and identifies the law at every nonnegative time.

### Construction and uniqueness on measures

The [one-collision gain](../FengWangKac/BoltzmannScatteringLaw.lean) takes two independent velocities and samples an outgoing direction from the normalized angular law. Equal inputs stay fixed, even if the common velocity has positive probability. Both [one collision](../FengWangKac/BoltzmannGainLaplace.lean) and [countable probability mixtures](../FengWangKac/BoltzmannMixture.lean) preserve the Laplace bound.

Write $r=1-e^{-b_0t}$ and $\mathcal Q$ for the gain probability. [Wild's series](../FengWangKac/BoltzmannWildSeries.lean) is

$$
\nu_t=(1-r)\sum_{n\ge0}r^n P_n,\qquad
P_0=\nu_0,\qquad P_{n+1}=\frac1{n+1}\sum_{i=0}^n\mathcal Q(P_i,P_{n-i}).
$$

[Termwise differentiation](../FengWangKac/BoltzmannWildDifferential.lean) and [regrouping the double series](../FengWangKac/BoltzmannWildDiagonal.lean) give the [measure equation](../FengWangKac/BoltzmannWildEquation.lean) for every bounded measurable test, including the right derivative at zero. [Total variation stability](../FengWangKac/BoltzmannMeasureStability.lean) gives a factor $e^{b_0t}$ and uniqueness. The [Duhamel formula](../FengWangKac/BoltzmannMeasureDuhamel.lean) holds in the same class.

### Gaussian factor and density estimates

[Bobylev's formula](../FengWangKac/BoltzmannBobylev.lean) follows from the pair duality for complex exponentials. The two outgoing frequencies preserve the sum of squared norms. The [thermal multiplier](../FengWangKac/BoltzmannThermalFourier.lean) therefore factors out, so [Gaussian convolution commutes with the evolution](../FengWangKac/BoltzmannThermalGain.lean).

The [subgaussian bound](../FengWangKac/BoltzmannSubgaussian.lean) forces zero mean and a [second moment at most $3\tau$](../FengWangKac/BoltzmannLaplaceSlope.lean). For $f_t=M_a*\nu_t$, [Jensen's inequality](../FengWangKac/BoltzmannSmearLower.lean) and [exponential tilting](../FengWangKac/BoltzmannSmearBounds.lean) give

$$
e^{-3\tau/(2a)} M_a(v) \le f_t(v)
\le (2\pi a)^{-3/2} e^{-|v|^2/(2(a+\tau))}.
$$

The tilt uses $\xi=v/(a+\tau)$, which keeps the exact upper variance for the density. The initial data now meet the hypotheses of the particle moment theorem. [Testing the strong operator](../FengWangKac/BoltzmannMaxwellWeak.lean) against bounded measurable functions identifies it with the [gain density minus loss](../FengWangKac/BoltzmannSmearOperator.lean) almost everywhere. [Time regularity and joint measurability](../FengWangKac/BoltzmannSmearEvolution.lean) give a common exceptional set of velocities for the integrated equation.

### Decay towards the equilibrium Gaussian

[Maxwell relaxation](../FengWangKac/BoltzmannWeightedRelaxation.lean) holds for every $B'>a+\tau$. The constants $C,c>0$ depend only on $a,\tau,B'$ and are chosen before the initial law, the angular kernel and time. If $m=a+\tfrac13\int |y|^2\,d\nu_0(y)$, then

$$
\|D^j(f_t-M_m)(v)\|\le C e^{-c B_2 t} e^{-|v|^2/(2 B')},\qquad j=0,1,2 .
$$

Here $D$ is the Fréchet derivative, with operator norm for each derivative. The argument uses no lower bound on the scattering angle. The cutoff mass $b_0$ can be arbitrarily large.

* [Angular averaging](../FengWangKac/BoltzmannQuadraticEvolution.lean) identifies a quadratic profile $q_t$ with anisotropy reduced by $e^{-3B_2t/4}$. For $G_t=e^{-q_t}$ the [Bobylev residual](../FengWangKac/BoltzmannComparisonDefect.lean) is bounded by a multiple of $B_2e^{-3B_2t/2}|\xi|^4 e^{-a|\xi|^2/2}$. The [c…23317 tokens truncated…lower bounds on the shrinking interval, and the obstruction for the ordinary time-integrated large-change gain. No separate existence theorem or initial $L^1$ increment estimate is needed for this example. The lower bound concerns a sequence of times tending to zero.

## Short-time propagation of a strict initial Gaussian gap

[very_soft_initial_inverse](../FengWangKac/BoltzmannVerySoftInitialInverse.lean) assumes $A_0<2a_0$ only at time zero. It constructs a conservative solution and proves the bound $K/N$, with all marginal estimates, on a common interval $[0,\tau]$ of positive length. The same conclusion holds for any given regular solution by uniqueness, even when its original comparison constants fail the gap condition.

The proof fixes an arbitrary $0<s<a_0$ before choosing the interval. [The tail datum](../FengWangKac/BoltzmannAppendixFixedTail.lean) allows $s>1$. [Initial height and mass](../FengWangKac/BoltzmannAppendixFixedProfile.lean) use the positive difference $a_0-s$. A [coupled growth estimate](../FengWangKac/BoltzmannAppendixFixedGrowth.lean) chooses [a common time](../FengWangKac/BoltzmannAppendixFixedTime.lean) before either weighted quantity can double. [The lower comparison](../FengWangKac/BoltzmannAppendixFixedGaussian.lean) keeps $A_0$, and [the limit](../FengWangKac/BoltzmannAppendixFixedLimit.lean) retains both exponents. Taking $s$ between $A_0/2$ and $a_0$ proves the claim. Independence of the particle solution from the Gaussian envelope allows the original constants in the master equation.

## Bounded global classical solutions

[GlobalClassical.regular](../FengWangKac/BoltzmannLongClassical.lean) obtains logarithmic control on every compact interval, including time zero. It assumes bounded classical evolution with an initial trace in $L^1$ and weighted spatial derivatives on positive-time strips. [GlobalClassical.rates](../FengWangKac/BoltzmannLongClassicalRates.lean) proves conservation and all the compact-time estimates for one family of particle solutions, chosen using the original datum. The uniform-in-time result in the same file additionally takes Fisher monotonicity and the normalized averaging theorem.

## Fisher information under the angular hypothesis

[The global theorem](../FengWangKac/BoltzmannFisherUniform.lean) proves that $I(f_t)=4\int |\nabla\sqrt{f_t}|^2$ is nonincreasing for **all** $t\ge0$. It starts with a bounded global classical solution, the initial bounds, the angular law, the [sphere inequality](../FengWangKac/BoltzmannFisherSphere.lean) of [Imbert, Silvestre and Villani, (1.4)](https://arxiv.org/abs/2409.01183) for the unfolded kernel and $\gamma^2\le4\Lambda$. Any admissible constant suffices. The theorem **Fisher.uniform** feeds this conclusion into the long-time proof. The [direct proof](#direct-relaxation-from-a-fisher-bound) then removes the averaging hypothesis.

1. For an even log profile $g$ the angular derivative is $e\times\nabla g(e)$. The [folding identity](../FengWangKac/BoltzmannFisherFolding.lean) uses evenness in the second direction. On each [collision sphere](../FengWangKac/BoltzmannFisherPair.lean) use the logarithm of the two-particle product. [Integration over the center and speed](../FengWangKac/BoltzmannFisherIntegratedGap.lean) controls the radial remainder by the angular dissipation. The [near-diagonal estimates](../FengWangKac/BoltzmannFisherRemainder.lean) retain the cancellation that compensates for the inverse square of the speed.
2. [Transport of the two score vectors](../FengWangKac/BoltzmannFisherCarrier.lean) splits the variation into center, radial and rotation terms. [Reversing collisions and completing the radial square](../FengWangKac/BoltzmannFisherReversal.lean) gives a [signed bound](../FengWangKac/BoltzmannFisherSymmetrization.lean). For angular cutoffs, [the derivative of the collision operator](../FengWangKac/BoltzmannFisherTransfer.lean) realizes this variation.
3. [Integration by parts](../FengWangKac/BoltzmannFisherParts.lean) replaces the velocity derivative by the test $\psi_f=-|\nabla\log f|^2-2\Delta\log f$. [Both integrals](../FengWangKac/BoltzmannFisherLimit.lean) converge as the cutoff vanishes. Only then is the sphere inequality used to conclude [nonpositive production](../FengWangKac/BoltzmannFisherProduction.lean), $\int\psi_f Q(f,f)\le0$.
4. [The support identity](../FengWangKac/BoltzmannFisherSupport.lean) gives $\int\psi_f g\le I(g)$ with equality at $f=g$. [Differentiation with a fixed test](../FengWangKac/BoltzmannFisherTime.lean) proves [local Lipschitz continuity](../FengWangKac/BoltzmannFisherContinuity.lean) of $I$ at positive times. A [maximum argument](../FengWangKac/BoltzmannFisherComparison.lean) applied to $I(f_t)-\varepsilon t$ proves monotonicity. [The initial endpoint](../FengWangKac/BoltzmannFisherMonotone.lean) follows from the integrated equation.

## Global corollary for an unfolded angular kernel

[ISV.corollary](../FengWangKac/BoltzmannISVCorollary.lean) uses the [existence and smoothing input](../FengWangKac/BoltzmannISVExistence.lean) corresponding to [Imbert, Silvestre and Villani, Theorems 1.6, 2.1 and Section 10](https://arxiv.org/abs/2409.01183). The input is an explicit proposition. It supplies a bounded classical solution with an initial trace and derivative decay on positive-time strips for data satisfying all polynomial weights.

For $\gamma+\nu\ge-2$, [ISV.through_critical](../FengWangKac/BoltzmannCriticalCorollary.lean) gives the classical conclusion and uniform entropic chaos directly under the criterion and the datum hypotheses of the paper. The same file supplies the sharper [Continuation.classical_through_critical](../FengWangKac/BoltzmannCriticalCorollary.lean) with just the sphere inequality on the unfolded kernel in addition to the power law. [ISV.uniform_crossing](../FengWangKac/BoltzmannHSUkCorollary.lean) extends the result to $\gamma+\nu\ge-2-\delta$ with a positive width depending on the angular law and the initial bounds. [ISV.near_equilibrium](../FengWangKac/BoltzmannHSLlCorollary.lean) gives the result for small initial relative entropy throughout the very soft range. The external existence statement for more general data remains unproved here.

The [initial weight estimate](../FengWangKac/BoltzmannISVWeights.lean) works for every real exponent. For $\alpha(r)=(2r)^\gamma$ the [radial derivative ratio](../FengWangKac/BoltzmannISVPower.lean) is $|\gamma|$. We take $s=\nu/2$ and impose the stated two-sided comparison with $|\sin\theta|^{-2-\nu}$ and the sphere criterion on the unfolded kernel. [Folding the reflected collision integral](../FengWangKac/BoltzmannISVFolding.lean) transfers the solution to the equation used throughout this project.

The conclusions include uniqueness in the interior class, bounds on each finite interval, the short-time inverse rate when the initial exponents allow it, and Fisher monotonicity. [ISV.uniform](../FengWangKac/BoltzmannISVCorollary.lean) uses the normalized averaging theorem. [Relaxation.corollary](../FengWangKac/BoltzmannRelaxationUniform.lean) gives uniform entropic chaos for the same particle family without this additional input.

## Direct relaxation from a Fisher bound

[Relaxation.uniform](../FengWangKac/BoltzmannRelaxationUniform.lean) proves the Section 16 conclusions from a regular solution and a uniform bound on $\int|\nabla\sqrt{f_t}|^2$ for $t\ge1$. **Relaxation.classical** supplies this bound from the sphere criterion for a bounded global classical solution. **Relaxation.corollary** starts from the initial datum and uses the global existence and smoothing input described above. All three results dispense with the normalized averaging hypothesis. The argument works in the original coordinates for the class used in the paper. It does not cover the full class of weak solutions in the theorem of Carlen, Carvalho and Lu.

### Selecting late times with control of the tails

Write $M_j(f)=\int\langle v\rangle^j f(v)\,dv$, $X=\langle v\rangle$, $Y=\langle w\rangle$, $r=|v-w|$ and $c=\cos\theta$. For the two outgoing directions reflected across the incoming axis, the [sum of the two changes](../FengWangKac/BoltzmannRelaxationSixth.lean) in $X^6+Y^6$ equals

$$
\tfrac32(X^2+Y^2)\left(q^2-(X^2-Y^2)^2(1-c^2)\right),
\qquad q=r(v+w)\cdot(\sigma-c e).
$$

When $X\ge8Y$, [the expression after removing the factor $3/2$](../FengWangKac/BoltzmannRelaxationDrift.lean) is at most $-X^6(1-c^2)/2$. Since $\gamma+3>0$, the [negative term after multiplying by $r^\gamma$](../FengWangKac/BoltzmannRelaxationPower.lean) can absorb any prescribed multiple of $X^3(1-c^2)$ at sufficiently large $X$. The [remaining singular factor](../FengWangKac/BoltzmannRelaxationSingular.lean) is controlled by local integrability of $r^\gamma$, mass and the uniform cubic integral supplied by Sobolev. [Truncation of the test](../FengWangKac/BoltzmannRelaxationWeak.lean) and [removal of the cutoffs](../FengWangKac/BoltzmannRelaxationProduction.lean) give

$$
\frac{d}{dt} M_6(f_t) \le \tfrac34 \beta_2 (K-M_3(f_t)),\qquad t\ge1.
$$

Apply the [mean value theorem](../FengWangKac/BoltzmannRelaxationSlope.lean) to entropy plus $\varepsilon M_6$. Its lower bound yields arbitrarily late times with derivative at least $-3\varepsilon\beta_2/4$. Sending $\varepsilon$ to zero gives [a single sequence](../FengWangKac/BoltzmannRelaxationSamples.lean) with $M_3\le K+1$ and vanishing entropy dissipation.

### Identifying the limiting density

1. For $F=f(v)f(w)$ the [unweighted integral of $|F'-F|$](../FengWangKac/BoltzmannRelaxationVanishing.lean) tends to zero along the sequence. The [pointwise comparison](../FengWangKac/BoltzmannRelaxationScalar.lean) uses the entropy dissipation, the integrable weight $1+r^3$ against both products, and the omitted angular fraction $1-\min(1,n b)$. The last contribution tends to zero by positivity almost everywhere of the unfolded angular kernel.
2. [Rotation of the relative velocity](../FengWangKac/BoltzmannRelaxationInvariance.lean) and [Gaussian convolution](../FengWangKac/BoltzmannRelaxationBalance.lean) convert this integral into pointwise control of every collision defect of the smoothed density. At fixed variance the smoothed sequence has [positive continuous equilibrium limits](../FengWangKac/BoltzmannRelaxationLimit.lean) along subsequences.
3. The [classification proof](../FengWangKac/BoltzmannRelaxationClassification.lean) splits a continuous collision invariant into an additive odd part and a radial even part affine in squared radius. The smoothed third moments control [energy-weighted convergence](../FengWangKac/BoltzmannRelaxationWeighted.lean). Consequently the limit and the smoothed target Maxwellian have the same mass, mean and energy. Their log ratio is a collision invariant, so [strict monotonicity of the logarithm](../FengWangKac/BoltzmannRelaxationIdentify.lean) proves equality.
4. If $\int|\nabla\sqrt f|^2\le B$, [integration along a segment](../FengWangKac/BoltzmannRelaxationTranslation.lean) bounds the $L^1$ translation error by $(1+B)|z|$. [Averaging the shifts](../FengWangKac/BoltzmannRelaxationApproximation.lean) bounds the error for variance $a$ by $2(1+B)\sqrt a$. This [removes the smoothing](../FengWangKac/BoltzmannRelaxationRecovery.lean) uniformly along the sequence.
5. The [relative entropy argument](../FengWangKac/BoltzmannRelaxationConvergence.lean) yields convergence at all large times. If $g$ is the equilibrium, mass and energy conservation allow one to use only the deficit $(g-f)_+$ in the [weighted estimate](../FengWangKac/BoltzmannRelaxationDeficit.lean),

$$
\int (1+|v|^2)|f-g|\,dv\ \le\ \sqrt{2 M_4(g)\|f-g\|_1}.
$$

This proves [energy-weighted convergence and its time average](../FengWangKac/BoltzmannRelaxationFull.lean). Only the equilibrium needs a fourth moment in this last step.

## Examples of initial data

[Normalization](../FengWangKac/BoltzmannExamplesPotential.lean) turns a potential $V$ with $V(v)\ge a|v|^2-c$, $a>0$, and the stated derivative bounds into a probability density proportional to $e^{-V}$. The [Gaussian example](../FengWangKac/BoltzmannExamplesQuadratic.lean) takes $V(v)=P(v-w,v-w)$ for an arbitrary positive definite bilinear form. Compactness of the unit sphere supplies a positive lower bound for this individual form, with no restriction on its condition number.

[Finite mixtures](../FengWangKac/BoltzmannExamplesMixture.lean) allow different means and quadratic forms. The weights are nonnegative and sum to one. The proof uses closure of the derivative bounds relative to the density under convex combination. [Examples.Admissible.rates](../FengWangKac/BoltzmannExamplesRates.lean) applies the local existence and entropy estimates to this class.

For $V(v)=|v|^2+\langle v\rangle$, the [pointwise bounds](../FengWangKac/BoltzmannExamplesRadial.lean) give the exponents $a=1$, $A=3/2$ since $\langle v\rangle\le1+|v|^2/2$. [Examples.radial_inverse](../FengWangKac/BoltzmannExamplesRates.lean) constructs the local conservative solution and proves the inverse-particle rate for this non-Gaussian example.

## Fisher monotonicity for the constructed solutions

[Fisher.regular_antitone](../FengWangKac/BoltzmannFisherRegular.lean) works on the entire closed interval of **any** solution in the integrated logarithmic class under the angular and sphere criteria. The score may be only locally Lipschitz. Thus the local solution constructed by the project satisfies both Fisher monotonicity and a bound for $\int f_t^3$ depending only on the initial Fisher information. [Fisher.local_rates and Fisher.regular_uniform](../FengWangKac/BoltzmannFisherRegularRates.lean) give the local results and the conclusions for a global regular trajectory, respectively.

The proof smooths $\log f$ on a compact velocity scale and then normalizes the exponential. [Score increments](../FengWangKac/BoltzmannFisherVariation.lean) control the derivative and its local Lipschitz constant with the common parameter $4L$. The [approximants](../FengWangKac/BoltzmannFisherApproximation.lean) retain two-sided Gaussian bounds. [Fisher information](../FengWangKac/BoltzmannFisherEnergyLimit.lean) and the [weighted equation error](../FengWangKac/BoltzmannFisherConsistency.lean) pass to the limit.

For two slices $f,g$ with the same logarithmic and Gaussian bounds and any $r\ge0$, [the resulting inequality](../FengWangKac/BoltzmannFisherInequality.lean) is

$$
r\big(I(f)-I(g)\big)\le
(16L^2+24L)\int(1+|v|^2)\left|r(f-g)-Q(f,f)\right|\,dv.
$$

For the smooth approximations this follows from the supporting functional and nonpositive production, with no derivative of $I$ in time. Set $f=f_t$, $g=f_s$ and $r=1/(t-s)$. The [mean value theorem](../FengWangKac/BoltzmannFisherSecant.lean) and the Gaussian majorant make the right side [tend to zero](../FengWangKac/BoltzmannFisherResidual.lean) as $s$ increases to $t$, even at the final endpoint. A positive maximum of $I(f_t)-I(f_0)-\varepsilon t$ is therefore impossible.

## Two refinements of Fisher monotonicity

Write $p=(v,w)$, $F=f(v)f(w)$ and $P=\nabla\log f(v)+\nabla\log f(w)$. Primes denote the outgoing pair. The [reversal estimate](../FengWangKac/BoltzmannCenterProduction.lean) retains the center term

$$
D_c(f)=\int\frac{F+F'}4 |P-P'|^2\,d\mu_{b,\gamma},
$$

where $\mu_{b,\gamma}$ is the collision measure. [Continuity under approximation](../FengWangKac/BoltzmannCenterLimit.lean) and [one-sided comparison](../FengWangKac/BoltzmannCenterComparison.lean) give the [integrated estimate](../FengWangKac/BoltzmannCenterIntegrated.lean)

$$
I(f_t)+\tfrac12\int_s^t D_c(f_\tau)\,d\tau\le I(f_s).
$$

For $0<\nu<1$, [Fisher.Weighted.uniform](../FengWangKac/BoltzmannWFIUniform.lean) also controls, on each finite horizon and independently of the stopping time,

$$
\int\langle v\rangle^4 f_t|\nabla\log f_t|^2\,dv
\quad\text{and}\quad \int\langle v\rangle^{12}f_t^3\,dv .
$$

The second bound follows by applying [Sobolev](../FengWangKac/BoltzmannHSEwSobolev.lean) to $\langle v\rangle^2\sqrt{f_t}$. For the first bound, put $E=|v|^2+|w|^2$, $S=1+E$, $r=|v-w|$. Let $s$ and $d$ be the half-sum and half-difference of the weights $\langle v\rangle^4,\langle w\rangle^4$. [Completing the mixed squares](../FengWangKac/BoltzmannWFISquare.lean) leaves the angular coefficient $s-d^2/s$. Both this coefficient and its outgoing analogue dominate the [collision invariant](../FengWangKac/BoltzmannWFIWeights.lean)

$$
\lambda=\max\{0,(2+E)^2/4-2Sr^2\}.
$$

The [sum over exchange and reversal](../FengWangKac/BoltzmannWFIQuartet.lean) is bounded above by the original balance with coefficient $2\lambda$ and two types of error. The [sphere hypothesis](../FengWangKac/BoltzmannHSLxShellGap.lean) treats the first term shell by shell, including the endpoint $\gamma^2=4\Lambda$. The remaining costs, up to constants and reversal, are

$$
(S+S/r)\frac{(F-F')^2}{F+F'},
\qquad S^2r F (|\nabla\log f(v)|^2+|\nabla\log f(w)|^2)|e-\sigma|.
$$

Here $e$ is the incoming direction. [Angular differentiation of the square root](../FengWangKac/BoltzmannHSLxMismatch.lean) controls the first error, while the [integrable first angular moment](../FengWangKac/BoltzmannHSLxChord.lean) controls the second. Their [integrals](../FengWangKac/BoltzmannHSLxCharge.lean) grow at most linearly in weighted Fisher information with a coefficient depending on ordinary information and the fourth moment. [Removing the angular cutoff](../FengWangKac/BoltzmannWFIWork.lean) and [comparison in time](../FengWangKac/BoltzmannHSEwPropagation.lean) give the assertion.

## Global construction in the subcritical range

[Continuation.subcritical](../FengWangKac/BoltzmannContinuationRates.lean) starts from the initial datum and the angular assumptions. Suppose that

$$
-3<\gamma\le -2,\qquad 0<\nu<2,\qquad \gamma+\nu>-2.
$$

Assume the two-sided angular power law on the folded hemisphere and the [sphere inequality](../FengWangKac/BoltzmannFisherSphere.lean) for the unfolded kernel with $\gamma^2\le 4\Lambda$. The result supplies a global solution in the integrated logarithmic class, uniqueness against solutions with an interior path and the strong trace, Fisher monotonicity, the finite-time particle estimates and uniform entropic chaos. The same solution converges to equilibrium in relative entropy and in energy-weighted $L^1$. The [lower Gaussian exponent](../FengWangKac/BoltzmannContinuationGlobal.lean) $L+1$ works for all finite intervals. Its prefactor can depend on the interval.

The proof below uses no external global existence, smoothing, moment propagation or relaxation theorem. The logarithmic score is locally Lipschitz. The [positive-time regularity proof](../FengWangKac/BoltzmannHSUgGlobal.lean) upgrades this solution to a classical one.

### Moment propagation

Reflection of the transverse direction cancels the first-order increment in the [polynomial pair test](../FengWangKac/BoltzmannContinuationPair.lean). For an even power $2n+4$ the angular error has a factor $|v-w|^2\sin^2\theta$ times a polynomial of order $2n+2$ in the larger bracket. The [weak identity](../FengWangKac/BoltzmannContinuationWeak.lean) and the [derivative bound](../FengWangKac/BoltzmannContinuationDerivative.lean) use the cubic integral to control the remaining convolution. Starting with the conserved second moment, [induction](../FengWangKac/BoltzmannContinuationMoments.lean) bounds every even moment uniformly over stopped solutions on a fixed time horizon. [Interpolation](../FengWangKac/BoltzmannContinuationWeights.lean) gives every polynomial weight at each exponent $1\le p<3$.

### Control at a large maximum

Write $M=f(v)=\max f$. Choose $-\gamma-2<\alpha<\min(1,\nu)$. The [interpolation parameters](../FengWangKac/BoltzmannContinuationExponents.lean) control the integral over $|v-w|<1$. The [loss frequency](../FengWangKac/BoltzmannContinuationLoss.lean) satisfies

$$
\int |v-w|^\gamma f(w)\,dw\le 1+C M^\alpha\langle v\rangle^{-3}.
$$

The half-angle change of variables leaves a nonnegative deficit $M-f(v+\mathrm{recoil})$ in the loss minus the displaced gain. [Clipping](../FengWangKac/BoltzmannContinuationClip.lean) discards partners with large velocity or high density using the second moment and cubic integral. The [volume identity](../FengWangKac/BoltzmannContinuationVolume.lean) for the displaced velocity costs $\tan(\theta/2)^{-3}$. The cubic integral therefore also controls the region where the displaced density exceeds $M/2$, once $M\theta$ is large enough.

On the [angular band](../FengWangKac/BoltzmannContinuationBand.lean) $U/M<\theta\le 2U/M$, the [remaining deficit](../FengWangKac/BoltzmannContinuationCuts.lean) is at least $c M\langle v\rangle^{-3}$. The band has measure at least $c' M^\nu$. Since $\alpha<\nu$, [absorption](../FengWangKac/BoltzmannContinuationPeaks.lean) gives $Q(f,f)(v)\le 2\beta_2 M$ above a height threshold depending only on the data, kernel and horizon. An [exponential barrier](../FengWangKac/BoltzmannContinuationBarrier.lean) then [excludes early stopping](../FengWangKac/BoltzmannContinuationInterval.lean). Uniqueness identifies the resulting trajectories on overlaps.

## Global construction on the critical line

Assume $\gamma+\nu=-2$. Then $0<\nu<1$. Under the same hypotheses on the initial datum and the angular law, [Continuation.critical](../FengWangKac/BoltzmannCriticalTheorem.lean) gives all the conclusions of the subcritical theorem. Here the argument uses both refinements of the Fisher estimate. At a global maximum $M=f(v)$ of a time slice write $X=\langle v\rangle$.

**Large velocities.** Set $Z=MX^4$. The [weighted cubic estimate](../FengWangKac/BoltzmannWFIUniform.lean) allows a [narrower angular band](../FengWangKac/BoltzmannHSUyBand.lean) of width proportional to $Z^{-1}$. The [singular convolution](../FengWangKac/BoltzmannHSUyLoss.lean) is at most $1+C Z^\nu/X^4$. After division by $M$, the angular deficit is at least $cZ^\nu/X^3$. Thus [absorption](../FengWangKac/BoltzmannHSUyAbsorption.lean) gives $Q(f,f)(v)\le2\beta_2 M$ for $X$ and $M$ sufficiently large.

**Bounded velocities.** Fix the radius beyond which the previous argument applies. On the remaining ball any sufficiently large maximum with $Q(f,f)(v)>0$ must have [a fixed amount of Fisher information nearby](../FengWangKac/BoltzmannHSEyPeaks.lean). More precisely, with $B_s=B(v,s)$,

$$
\int_{B_{U/M}} f(w)|\nabla\log f(w)|^2\,dw\ge c_0>0.
$$

One first localizes the [singular integral](../FengWangKac/BoltzmannHSEyLoss.lean) and then uses a [local Sobolev estimate](../FengWangKac/BoltzmannHSEySobolev.lean). The constants are uniform over stopped solutions on a fixed finite horizon.

**Local estimate.** For $0<\delta\le1/4$, the [local Fisher inequality](../FengWangKac/BoltzmannHSUzFisher.lean) reads

$$
\int_{B_\delta} f|\nabla\log f|^2
\le C\left(\delta^\nu D_c(f)+\delta^2+
  \delta^{-2}\int_{B_{C'\delta}}f\right).
$$

The [transverse comparison](../FengWangKac/BoltzmannHSUzPair.lean) averages over collision partners separated from the center and uses the cubic bound to exclude narrow cones. At fixed center of mass and relative speed, integrate the angular derivative of $F$ against a cutoff in a cap about the outgoing direction. This [bounds the tangential score](../FengWangKac/BoltzmannHSLzCap.lean) using $P-P'$, the partner score and the derivative of the cutoff. [Integration in the shell variables](../FengWangKac/BoltzmannHSUzShell.lean) and the angular lower bound give the displayed estimate.

There is a [choice of radius](../FengWangKac/BoltzmannHSEyRadius.lean) between $U/M$ and $U'/M$ for which the last term is arbitrarily small. Here $U'$ depends on the desired smallness and the cubic bound. Taking $M$ large makes the middle term small too. It follows that $M^\nu\le C D_c(f)$ at every such growing peak.

**Continuation.** The two regions give a common [relative growth estimate](../FengWangKac/BoltzmannCriticalRelative.lean) at large maxima,

$$
Q(f,f)(v) < d(1+D_c(f))M.
$$

The [exponential barrier](../FengWangKac/BoltzmannCriticalBudget.lean) has exponent $d(t+\int_0^t D_c(f_s)\,ds)$, bounded above by $d(T+2I(f_0))$ on $[0,T]$. The [stopping argument](../FengWangKac/BoltzmannCriticalExtension.lean) now gives a solution on every finite interval.


## Instantaneous classical regularity

For any logarithmic solution with $0<\nu<2$, [Third.spatial](../FengWangKac/BoltzmannHSUdClassical.lean) proves that $u(t,\cdot)$ is $C^2$ at each positive time. The bounds on its first two derivatives also give polynomial decay. The argument uses the third difference $\Delta_x\Delta_y\Delta_z u$ with $|x|,|y|,|z|\le h$. At a positive maximum, [angular cancellation](../FengWangKac/BoltzmannHSUdCollision.lean) controls the error while integration over a ball of recoil velocities gives a negative contribution. Taking the angular scale $h^{3/4}$ yields a [bound by $B h^{2+\alpha}/t$](../FengWangKac/BoltzmannHSUdBarrier.lean) with $\alpha>0$. [Dyadic interpolation](../FengWangKac/BoltzmannHSUdSmooth.lean) gives continuous second derivatives. The global corollary uses this estimate on each finite interval.

## Classical regularity with finite first angular moment

For $0<\nu<1$, [ClassicalUpgrade.spatial](../FengWangKac/BoltzmannHSUcClassical.lean) gives $C^2$ regularity in velocity at every time, with polynomial decay of the first two derivatives, for each solution in the integrated logarithmic class starting at a datum of the theorem. [Continuation.through_critical_classical](../FengWangKac/BoltzmannCriticalClassical.lean) gives a global classical solution together with all particle conclusions for $\gamma+\nu\ge-2$ and $\nu<1$. In particular [Continuation.critical_classical](../FengWangKac/BoltzmannCriticalClassical.lean) needs no additional restriction on the critical line.

The [criterion for second derivatives](../FengWangKac/BoltzmannHSUcDifferences.lean) uses uniform convergence of mixed difference quotients. It holds at [time zero](../FengWangKac/BoltzmannHSUcInitial.lean) by the initial logarithmic estimates and Gaussian decay. The [discrete product rule](../FengWangKac/BoltzmannHSUcProduct.lean) splits the collision quotient into the principal displacement and an error. At a maximum the displacement has the favorable sign. The [partner estimate](../FengWangKac/BoltzmannHSUcPartner.lean) and [angular bound](../FengWangKac/BoltzmannHSUcCollision.lean) control the error using the finite first angular moment. The [comparison argument](../FengWangKac/BoltzmannHSUcContact.lean) is uniform under angular cutoffs. [Iteration on consecutive intervals](../FengWangKac/BoltzmannHSUcStep.lean) propagates the criterion. For the specific smooth approximation with a Gaussian admixture, [ClassicalUpgrade.tilted_limit](../FengWangKac/BoltzmannHSUcLimit.lean) also proves pointwise convergence of both spatial derivatives in operator norm.

## Continuation at the critical Lebesgue exponent

Suppose $\gamma+\nu\le-2$ and retain the initial data, power law and sphere assumptions above. Write

$$
p=\frac{3}{3+\gamma+\nu},\qquad \chi=\frac{9}{3+\gamma}.
$$

For each finite $T>0$, consider the family of all time slices $g=u_t$ of solutions in the integrated logarithmic class starting from $f_0$, with $0\le t\le \tau\le T$ and $u$ defined through $\tau$. Assume that for this family

$$
\lim_{L\to\infty}\sup_g
\int_{\langle w\rangle^3g(w)\ge L}\langle w\rangle^\chi g(w)^p\,dw=0.
$$

[Critical.rates](../FengWangKac/BoltzmannCriticalPeaks.lean) constructs a unique global solution in the same class and proves the particle estimates and uniform chaos. [Critical.strict](../FengWangKac/BoltzmannCriticalStrict.lean) gives the same conclusion under a uniform $L^q$ bound on each such family for some $q>p$ that may depend on $T$. Indeed, interpolation with a sufficiently high even moment gives a bound at $p+\delta$ with weight $\chi+3\delta$ for $0<\delta<q-p$. [Truncation](../FengWangKac/BoltzmannCriticalInterpolation.lean) gains $L^{-\delta}$.

To see the role of the exponent, let $M=g(v)=\max g$ and $X=\langle v\rangle$. A [fixed truncation](../FengWangKac/BoltzmannCriticalTail.lean) gives a uniform bound on $\int(2g)^p$. In the [angular comparison](../FengWangKac/BoltzmannCriticalClip.lean) one can then use a band of width comparable to $M^{-p/3}$. Its [negative contribution](../FengWangKac/BoltzmannCriticalCollision.lean) to $2Q(g,g)(v)$ has magnitude at least $c M^{1+p\nu/3}X^{-3}$ for large $M$.

For the loss term choose $d>0$ and $r=d M^{-p/3} X^{-3/(3+\gamma)}$. Take $L$ large enough that the tail above is at most $d^3/2^\chi$. The [rescaled majorant](../FengWangKac/BoltzmannCriticalKernel.lean)

$$
k(y)=|y|^\gamma\mathbf1_{|y|<1}
       +|y|^{\gamma p/(p-1)}\mathbf1_{|y|>1/2}
$$

is integrable since $\gamma p/(p-1)<-3$. [Splitting the convolution](../FengWangKac/BoltzmannCriticalLoss.lean) at $|v-w|=1$ and applying Young's inequality in the high-density region yields

$$
\int |v-w|^\gamma g(w)\,dw
\le 1+ X^{-3}\big(C_\gamma L+
d^{3+\gamma}(1+\|k\|_1) M^{p\nu/3}\big).
$$

The [identity](../FengWangKac/BoltzmannCriticalRadius.lean) $M r^{3+\gamma}=d^{3+\gamma}M^{p\nu/3}X^{-3}$ makes the powers agree. [First choose $d$ small](../FengWangKac/BoltzmannCriticalThreshold.lean), then fix $L$, then increase the peak threshold. This gives $Q(g,g)(v)\le 2\beta_2 M$ and the same continuation argument applies.

The Fisher estimate gives a uniform cubic integral. Here $p\ge3$, so interpolation with polynomial moments alone does not yield the strict bound. For $\gamma+\nu<-2$, establishing the tail condition from the initial assumptions remains open. The case of equality is covered by the [direct argument](#global-construction-on-the-critical-line).

## A universal sphere bound in three dimensions

[Curvature.sphere_gap](../FengWangKac/BoltzmannCurvatureUniversal.lean) proves the Imbert–Silvestre–Villani inequality with $\Lambda=1$ for every angular kernel in the project. At $\gamma=-2$, [Curvature.endpoint](../FengWangKac/BoltzmannCurvatureEndpoint.lean) therefore gives the global construction and uniform entropic chaos from the initial datum and angular power law alone.

The proof uses the evenness of the spherical test to obtain a one-dimensional Fourier estimate. For an orthogonal frame $U$, set $e(t)=U(\cos t,\sin t,0)$ and $H(t)=\exp(g(e(t))/2)$. Then $H$ has period $\pi$. The [translation multiplier](../FengWangKac/BoltzmannGreatCirclePhase.lean) at frequency $2n$ has modulus $2|\sin(ns)|\le 2|n||\sin s|$. [Parseval's identity](../FengWangKac/BoltzmannGreatCirclePeriodic.lean) gives

$$
\int_0^\pi (H(t+s)-H(t))^2\,dt\le
\sin^2s\int_0^\pi |H'(t)|^2\,dt.
$$

[Frame averaging](../FengWangKac/BoltzmannCurvatureDifference.lean) removes the base point. For $x=e(0)$ and $y=e(s)$, the projection of $x\times\nabla g(x)-y\times\nabla g(y)$ onto $y$ selects the derivative at $x$ in the direction normal to the great circle, multiplied by $\sin s$ up to sign. The [squared projection](../FengWangKac/BoltzmannCurvatureProjection.lean) averages to the same energy as the great-circle derivative with this sine factor. The elementary inequality $(a-b)^2/(a+b)\le 2(\sqrt a-\sqrt b)^2$ and exchange of the two directions yield the [comparison at fixed separation](../FengWangKac/BoltzmannCurvatureFixed.lean). Integration uses nonnegative integrals, so the argument requires no finite angular mass.

## A critical local mass criterion

Write $\kappa=-(\gamma+\nu)\in(2,3)$ and $m_v(s)=\int_{\overline B(v,s)}g(w)\,dw$ for a time slice $g$. [Morrey.rates](../FengWangKac/BoltzmannMorreyCriterion.lean) proves the full family of conclusions for the integrated solution under a single smallness condition. There is a constant $\varepsilon>0$ independent of the horizon. For each $T>0$ it suffices that for some $s_0>0$ and $N_0$, uniformly over the local solutions with the prescribed datum stopped at $\tau\le T$,

$$
m_v(s)\le\varepsilon\,\langle v\rangle^{-6}s^\kappa,\qquad 0<s\le s_0,
$$

at every global maximum $M=g(v)$ satisfying both $M\ge N_0$ and $Q(g,g)(v)\ge N_0 M$. The [quantifiers in Dispersed](../FengWangKac/BoltzmannMorreyControl.lean) allow both thresholds to depend on $T$. A vanishing weighted Morrey bound uniform on finite horizons is sufficient.

Put $X=\langle v\rangle$. The [choice of scale](../FengWangKac/BoltzmannMorreyScale.lean) is $Mr^3=d X^{-3}r^\kappa$ for a fixed small $d$. For $M$ large one has $4(1+R)Xr\le s_0$ and $2r\le\pi/2$. Here $R$ is fixed by the conserved energy and the cubic bound. On $r<\theta\le2r$ a [bounded collision partner](../FengWangKac/BoltzmannMorreyClip.lean) forces the recoil velocity into the ball of radius $4(1+R)Xr$ about $v$. The [single-ball estimate](../FengWangKac/BoltzmannMorreyComparison.lean) then gives the [negative term](../FengWangKac/BoltzmannMorreyCollision.lean) $-c M X^{-3}r^{-\nu}$ in the upper bound for $2Q$. The mass condition ensures $64R\,m_v(4(1+R)Xr)\le Mr^3$ once $\varepsilon$ is small compared with $d$.

For the singular loss, bound the density by $M$ inside $B(v,r)$ and [sum the annuli](../FengWangKac/BoltzmannMorreyDyadic.lean) with radii doubling from $r$. The ratio is $2^{-\nu}$. The [resulting bound](../FengWangKac/BoltzmannMorreyLoss.lean) is

$$
\int |v-w|^\gamma g(w)\,dw
\le M r^{3+\gamma}\int_{|z|<1}|z|^\gamma\,dz
+\frac{2^\kappa}{1-2^{-\nu}}\frac{\varepsilon}{X^6}r^{-\nu}
+(s_0/2)^\gamma.
$$

Since $M r^{3+\gamma}=d X^{-3}r^{-\nu}$, [first choosing $d$, then $\varepsilon$](../FengWangKac/BoltzmannMorreyCoefficient.lean) gives [absorption](../FengWangKac/BoltzmannMorreyAbsorption.lean) and $Q(g,g)(v)\le 2\beta_2(s_0/2)^\gamma M$. The same [stopping argument](../FengWangKac/BoltzmannCriticalExtension.lean) proves global continuation.

[Morrey.concentration](../FengWangKac/BoltzmannMorreyCriterion.lean) records the converse obstruction. Failure of the global conclusions forces some fixed $\varepsilon,T>0$ for which arbitrarily high maxima with arbitrarily large relative growth violate the displayed mass bound at arbitrarily small radii. Excluding this concentration from the initial hypotheses in the strictly supercritical range remains open.

## Reduction to curvature production for a single density

In the strictly supercritical case let $2<\kappa=-(\gamma+\nu)<2p<3$. Put $H_f=-D^2\log f$ and

$$
\Phi_p(H)=\max_{(e_i)\text{ orthonormal}}\sum_{i=1}^3
    (\langle H e_i,e_i\rangle_+)^p,\qquad
J_p(f)=\int f(v)\Phi_p(H_f(v))\,dv.
$$

[The definition](../FengWangKac/BoltzmannHSEhPhi.lean) uses compactness of the space of frames. Only the positive part of the curvature enters. For any fixed coordinate direction $i$, [integration by parts](../FengWangKac/BoltzmannHSLhPrice.lean) yields

$$
\int f |\partial_i\log f|^{2p}\le
(2p-1)^p \int f(-\partial_{ii}\log f)_+^p .
$$

The [Hardy estimate](../FengWangKac/BoltzmannHSLhHardy.lean) then gives a [ball bound](../FengWangKac/BoltzmannHSLhMass.lean) of order $r^{2p}$. Interpolation with high moments gives the factor $\langle v\rangle^{-6}$ while keeping an exponent larger than $\kappa$. Thus [Clipped.rates](../FengWangKac/BoltzmannHSLhCriterion.lean) only requires uniform bounds on the three diagonal integrals on stopped intervals.

For a maximizing frame let $h_i=(H_f(e_i,e_i))_+$ and $\ell=D\log f(v)$. The [support at $v$](../FengWangKac/BoltzmannHessianSupport.lean) is the linear expression

$$
\mathcal L_v(g)=\sum_i p h_i^{p-1}\left(2\ell(e_i)D_{e_i}g-
  \ell(e_i)^2 g-D^2_{e_i,e_i}g\right)-(p-1)\sum_i h_i^p g.
$$

For another positive smooth density $g$, this expression is bounded by $g(v)\Phi_p(H_g(v))$ and equality holds for $g=f$. A [measurable maximizing frame](../FengWangKac/BoltzmannHSEhSelection.lean) exists. [Differentiating simultaneous translations of both velocities](../FengWangKac/BoltzmannHSUhTransfer.lean) expresses the integral of $\mathcal L_v(Q(f,f))$ as a collision integral for cutoff kernels.

**Remaining inequality.** For some $p$ as above and a fixed $K\ge0$, one needs the following upper bound for the tilted angular cutoffs $b_\epsilon$, or a different estimate that excludes concentration,

$$
\int\mathcal L_v\big(Q_{b_\epsilon,\gamma}(f,f)\big)\,dv\le K(1+J_p(f)).
$$

[Static](../FengWangKac/BoltzmannHessianCriterion.lean) allows the cutoff threshold to depend on the Gaussian and logarithmic constants of the class of smooth profiles. The same $K$ must work for all these classes. [Production](../FengWangKac/BoltzmannHessianProduction.lean) also permits an integrable majorant with this bound and a pointwise choice of supporting frames.

[Hessian.rates](../FengWangKac/BoltzmannHessianRates.lean) proves the implication from this stationary hypothesis to a global classical solution and the particle conclusions. The argument uses [one-sided comparison](../FengWangKac/BoltzmannHessianSlope.lean) on smooth cutoff orbits to get $1+J_p(f_t)\le(1+J_p(f_0))e^{(K+1)t}$. The [approximation theorem](../FengWangKac/BoltzmannHessianApproximation.lean) keeps the orbits and their initial mixtures. [Convergence of the curvature functional](../FengWangKac/BoltzmannHessianLimit.lean) passes the estimate to every stopped solution. The stationary inequality itself remains unproved.

## Two-particle balance and spectral defect

[Hessian.of_production](../FengWangKac/BoltzmannHessianPowers.lean) allows any
$\kappa<2p\le4$ by first decreasing the exponent in the a priori bound.
[Hessian.of_balance](../FengWangKac/BoltzmannHessianBalance.lean) reduces the same
conclusions to an integral inequality on collision events. Write $(v,w)$
for the incoming pair and $(z,y)$ for the outgoing pair. Set
$S_v=D\log f(v)$, $H_v=-D^2\log f(v)$, and $F=f(v)f(w)$.
For maximizing data $(e_i(v),h_i(v))$ define

$$
A_v=p\sum_i h_i(v)^{p-1} e_i(v)\otimes e_i(v),\qquad
V_v(H)=\Phi_p(H_v)+A_v:(H-H_v).
$$

Write $A[a,b]$ for the contraction of $A$ with the two covectors $a,b$.
For the first observed particle define

$$
\begin{aligned}
D(v,z)&=\Phi_p(H_v)-V_z(H_v)+A_z[S_z-S_v,S_z-S_v],\\
R(v,w,z)&=(A_z-A_v):(H_w-S_w\otimes S_w)+2A_z[S_z-S_v,S_w].
\end{aligned}
$$

[Collision reversal and exchange](../FengWangKac/BoltzmannHSUhExchange.lean)
and the [exact splitting](../FengWangKac/BoltzmannHessianDecomposition.lean)
express twice the integrated first variation as the integral of

$$
F\big(R(v,w,z)+R(w,v,y)-D(v,z)-D(w,y)\big)
$$

against the cutoff collision law. In particular the sufficient bound for
this integral is $2K(1+J_p(f))$. The [coercive estimate](../FengWangKac/BoltzmannHessianDissipation.lean)
for $1<p\le2$ is

$$
D(v,z)\ \ge\ A_z[S_z-S_v,S_z-S_v]+(p-1)
\sum_{i,j} |\langle e_i(v),e_j(z)\rangle|^2
  \big(h_i(v)^{p/2}-h_j(z)^{p/2}\big)^2.
$$

It follows from a [scalar weighted mean inequality](../FengWangKac/BoltzmannHessianScalar.lean),
[diagonalization](../FengWangKac/BoltzmannHessianSpectral.lean) and
[transfer between maximizing frames](../FengWangKac/BoltzmannHessianBasis.lean).
The unresolved term is the integrated contribution of $R$ after allowing
for the two defects. Pointwise nonnegativity of $D$ alone does not control it.

## Radial scalar estimates at a Gaussian

Let $w(r)=r^2 e^{-r^2/2}$, $\ell=n(n+1)$ with $n\ge2$, and let
$N_\ell=-\partial_r^2-(2/r-r)\partial_r+\ell/r^2$.
For $-3<\gamma\le-2$, $1<p\le3/2$, $k\in\mathbb N$, put
$c=2/(p-1)-1+2k$, $d=k(k+2/(p-1)-1)$ and $Z=r^{\gamma/2}h$.
[GaussianMode.mode_regular_coercive](../FengWangKac/BoltzmannHSLiModes.lean)
proves, for $h(r)=r^n P(r^2)$ with $P$ a real polynomial,

$$
\int_0^\infty w r^\gamma h(N_\ell^2+cN_\ell+d)h\,dr
\ \ge\ \int_0^\infty w\big(2|Z'|^2+|Z|^2/4\big)\,dr.
$$

Both integrals exist, and the first is positive if $h$ is nonzero at
some positive radius. The [compact support version](../FengWangKac/BoltzmannHSLiCompact.lean)
also allows $\gamma=-3$ for smooth functions supported away from zero.
These are scalar estimates motivated by the Gaussian linearization.
The spectral expansion of the full collision operator and the nonlinear
balance above are separate questions.
