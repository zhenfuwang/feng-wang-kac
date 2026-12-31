# From Kac's particle system to the Boltzmann equation by relative entropy

This guide follows the Boltzmann manuscript by Xuanrui Feng and Zhenfu Wang. Theorems here live in the namespace `FengWangKac.Boltzmann`. The particle generator divides by $N-1$. The surface measure has mass $4\pi$. A rate includes the angular density against this surface measure.

The [list of open results](../README.md#boltzmann-results-still-open-in-lean) distinguishes the continuum inputs from the conclusions derived in Lean. See [continuation beyond the critical line](BoltzmannContinuation.md) for the extended global range, the exact entropy balance for viscosity limits, partial regularity, uniform estimates through a possible first singularity, the [joint limit at large times](BoltzmannContinuation.md#joint-limit-at-large-times) and the global [two-particle criterion](BoltzmannContinuation.md#the-two-particle-criterion-for-all-times).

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

* [Angular averaging](../FengWangKac/BoltzmannQuadraticEvolution.lean) identifies a quadratic profile $q_t$ with anisotropy reduced by $e^{-3B_2t/4}$. For $G_t=e^{-q_t}$ the [Bobylev residual](../FengWangKac/BoltzmannComparisonDefect.lean) is bounded by a multiple of $B_2e^{-3B_2t/2}|\xi|^4 e^{-a|\xi|^2/2}$. The [cubic dissipation](../FengWangKac/BoltzmannCubicScale.lean) lies between $B_2/4$ and $B_2/2$.
* A [dual comparison principle](../FengWangKac/BoltzmannNormComparison.lean) works for a bounded family of vector-valued errors and a possibly unbounded barrier. It applies directly to the Fourier error, including at $\xi=0$. [Third-order Taylor control](../FengWangKac/BoltzmannFourierTaylor.lean) gives the initial bound. [Propagation](../FengWangKac/BoltzmannCubicRelaxation.lean) gives $|\widehat f_t-G_t|\le C e^{-B_2t/8}|\xi|^3$. This proves finiteness of the cubic distance without assuming covariance matching. [Identification at zero](../FengWangKac/BoltzmannWildCovariance.lean) then gives the full covariance law $\Sigma_t-m I=e^{-3B_2t/4}(\Sigma_0-m I)$ and conservation of energy.
* For [uniform decay through two derivatives](../FengWangKac/BoltzmannUniformRelaxation.lean), split the temperature $a$ into two equal parts. Apply the Fourier bound to the first smoothed law and use [Gaussian inversion](../FengWangKac/BoltzmannSmearInversion.lean) with the other half. [Two spatial increments](../FengWangKac/BoltzmannInverseShift.lean) cost at most two extra powers of the frequency. This retains $e^{-B_2t/8}$ in the unweighted norm. Finally [Gaussian derivative envelopes](../FengWangKac/BoltzmannSmearDerivatives.lean) at an intermediate variance give the weighted statement by interpolation.

### The uniform cutoff entropy theorem

[uniform_cutoff_maxwell](../FengWangKac/BoltzmannUniformCutoff.lean) proves that for $a>0$ and $0\le\tau<a/2$ there is a constant $K(a,\tau)$ such that

$$
H_N(F_t^N\mid f_t^{\otimes N})\le K(a,\tau)/N .
$$

The quantifiers cover every admissible input law, every folded kernel with finite angular mass, every $N\ge2$, every particle solution in the cutoff uniqueness class and every $t\ge0$.

1. [Subtract the equilibrium product](../FengWangKac/BoltzmannPairDeparture.lean) and write the remainder as two products, each containing one decaying factor. For a displacement of norm at most one, a [local Taylor bound](../FengWangKac/BoltzmannLocalTaylor.lean) costs a fixed increase in the Gaussian variance. For a larger displacement, [energy conservation at the endpoints](../FengWangKac/BoltzmannPairEnvelope.lean) bounds the increment by a multiple of the squared displacement. Reflection about the incoming axis gives the required angular cancellation in both regimes.
2. The resulting [ratio estimate](../FengWangKac/BoltzmannDecayingExcess.lean) has the factor $B_2 e^{-cB_2t} (1+U)e^{(1/(2a)-1/(2B'))U}$, with $U=|v|^2+|w|^2$. [The two projections](../FengWangKac/BoltzmannCenterTransfer.lean) and the [centered kernel](../FengWangKac/BoltzmannMaxwellExcessWeight.lean) admit the same time factor times $g(v)g(w)$ for the energy weight chosen above.
3. [Identify density entropy with KL divergence](../FengWangKac/BoltzmannDensityKL.lean), including particle densities that vanish on a set of positive volume. The multiplicative estimate for the [absolute pair statistic](../FengWangKac/BoltzmannProductStatistic.lean) gives [production](../FengWangKac/BoltzmannMaxwellProduction.lean) at most $C B_2 e^{-cB_2t}(H_N+1/N)$ on each normalized restriction retaining at least half the initial mass. The loss in the moment bound is at most a factor of two.
4. [Time-dependent Grönwall](../FengWangKac/BoltzmannDecayingGronwall.lean) gives a multiplier at most $e^{C/c}$. [Exhaustion](../FengWangKac/BoltzmannDecayingBalance.lean) sends the initial entropy cost $-\log Z/N$ to zero as the retained mass $Z$ tends to one.

### Removing the angular cutoff for Maxwell molecules

[maxwell_molecules](../FengWangKac/BoltzmannMaxwellTheorem.lean) proves the uniform bound
$\sup_{t\ge 0} H_N(t)\le K(a,\tau)/N$ for every $N\ge 2$. The initial law is the convolution of $M_a$ with a probability measure of Laplace proxy $\tau$ and $0\le\tau<a/2$. The constant is fixed before the input measure, the folded angular kernel and the particle number. Only a finite positive second angular moment is required. The particle solution is the one selected by [particle_limit](../FengWangKac/BoltzmannParticleLimit.lean).

* [MaxwellWeak](../FengWangKac/BoltzmannMaxwellWeakLaw.lean) tests the integrated equation on bounded $C^2$ functions with bounded derivatives. The angular average pairs each direction with its reflection about the incoming axis. The [Hessian bound](../FengWangKac/BoltzmannWeakTail.lean) controls the removed angles by the second moment of the law times the omitted angular second moment.
* [Quadratic Fourier comparison](../FengWangKac/BoltzmannQuadraticComparison.lean) allows for tails in both equations. The common angular domain contributes no growth since $|\xi^+|^2+|\xi^-|^2=|\xi|^2$. Sending the common cutoff to zero proves [uniqueness](../FengWangKac/BoltzmannMaxwellUniqueness.lean) even among measure solutions with a bounded second moment.
* Gaussian inversion gives [uniform convergence of densities](../FengWangKac/BoltzmannMaxwellDensity.lean) over all velocities on each finite time interval. The [Laplace bound](../FengWangKac/BoltzmannThermalTest.lean), the two Gaussian envelopes and [exact covariance law](../FengWangKac/BoltzmannMaxwellCovariance.lean) pass to the limit. In particular $\Sigma_t-mI=e^{-3\beta_2 t/4}(\Sigma_0-mI)$. The [pair integrals](../FengWangKac/BoltzmannWeakRateLimit.lean) and [time integral](../FengWangKac/BoltzmannWeakTimeLimit.lean) converge, which gives a [conservative solution](../FengWangKac/BoltzmannMaxwellSolution.lean) with the prescribed initial value.
* [Lower semicontinuity](../FengWangKac/BoltzmannEntropyRemoval.lean) uses strong particle convergence at each time and pointwise convergence of the moving tensor reference. The theorem also applies to any nonnegative measurable density representative of a weak solution with the same initial law.

### Bobylev–Krook–Wu solutions

For $3/5<T_0<1$, [BKW.uniform_rate](../FengWangKac/BoltzmannBKWTheorem.lean) proves the conservative equation and the estimate $\sup_{t\ge0}H_N(t)\le K(T_0)/N$. The result applies to every folded kernel in the Maxwell theorem. The proof computes the time derivative of the explicit profile
$$
T=1-(1-T_0)e^{-\beta_2t/4},\qquad f_t(v)=M_T(v)(a+c|v|^2),\qquad
a=\frac{5T-3}{2T},\quad c=\frac{1-T}{2T^2}.
$$

1. [Gaussian moments](../FengWangKac/BoltzmannThermalMoments.lean) from the moment generating function give $3T$, $15T^2$ and $T|\xi|^2$ for the mean squared speed, the fourth moment and the directional second moment. These identities verify [mass one, momentum zero and energy three](../FengWangKac/BoltzmannBKWDensity.lean).
2. The [angular average](../FengWangKac/BoltzmannBKWAngular.lean) of the change in the product of squared speeds gives the [exact excess kernel](../FengWangKac/BoltzmannBKWExcess.lean), also at equal velocities. Its [projection](../FengWangKac/BoltzmannBKWOperator.lean) yields $Q(f,f)=M_T\beta_2 c^2(|v|^4-10T|v|^2+15T^2)/4$. This equals the [time derivative](../FengWangKac/BoltzmannBKWDerivative.lean) pointwise. The [solution theorem](../FengWangKac/BoltzmannBKWSolution.lean) passes to singular angular densities using the preceding weak stability result.
3. The centered kernel is bounded by $3\beta_2(c/a)(2+|v|^2+|w|^2)$. The [time coefficient](../FengWangKac/BoltzmannBKWDecay.lean) is at most $3(1-T_0)\beta_2 e^{-\beta_2 t/4}/(T_0(5T_0-3))$. [Additive statistics](../FengWangKac/BoltzmannAdditiveStatistic.lean) and [integration in time](../FengWangKac/BoltzmannAdditiveRate.lean) give a constant independent of the angular second moment. The same calculation works for each cutoff with its own second moment.

### Maxwell marginals and sharpness

[maxwell_marginals and BKW.marginals](../FengWangKac/BoltzmannMaxwellMarginals.lean) give
$\sup_{t\ge0}\|F_{N,k}(t)-f_t^{\otimes k}\|_1\le\sqrt{2Kk/N}$ for $1\le k\le N$. The [normalized marginal inequality](../FengWangKac/NormalizedMarginal.lean) uses exchangeability and includes the last incomplete block.

[Covariance separation](../FengWangKac/BoltzmannCovarianceGap.lean) gives a positive lower bound on the full $L^1$ distance, and thus on $NH_N(t)$, for every sufficiently large $N$. The proof tests the conserved momentum with the real part of a [plane wave](../FengWangKac/BoltzmannMomentumTest.lean) of frequency $\xi/\sqrt N$. The [central limit calculation](../FengWangKac/BoltzmannMomentumLimit.lean) only needs centering and a finite second moment. The limit of the difference of the tests is
$$
e^{-\xi^\top\Sigma_0\xi/2}-e^{-\xi^\top\Sigma_t\xi/2}.
$$

[maxwell_sharpness](../FengWangKac/BoltzmannMaxwellSharpness.lean) proves $\liminf_{N\to\infty}NH_N(t)>0$ at each fixed $t>0$ for subgaussian convolution data with nonzero anisotropy in some direction. This includes the [equal mixture of the atoms at $u$ and $-u$](../FengWangKac/BoltzmannSymmetricAtoms.lean) for $0<|u|^2<a/2$, for which the Laplace bound follows from $\cosh x\le e^{x^2/2}$.

## Soft potentials

[SoftSolution](../FengWangKac/BoltzmannSoftSolution.lean) requires a probability density $f_t=M_a h_t$ on $[0,T]$, $h_t\ge m>0$, and a uniform $C_b^2$ bound $L$ on $h_t$. The equation holds in time-integrated form at each velocity. Its [collision integral](../FengWangKac/BoltzmannReflectedOperator.lean) pairs two outgoing directions related by reflection about the incoming axis before integrating over the angle. At zero relative speed the increment vanishes. Time continuity at every velocity and [joint measurability](../FengWangKac/BoltzmannSoftReference.lean) follow from these hypotheses.

For $-2\le\gamma\le0$, [moderately_soft](../FengWangKac/BoltzmannModeratelySoft.lean) proves
$$
  H_N(t)\le\frac{e^{Ct}-1}{N},\qquad
  C=1+\mathrm{softLinearConstant}(a,m,L,\beta_2,1)
$$
for every $N\ge2$ and $0\le t\le T$. No angular cutoff is needed. [moderately_soft_unique](../FengWangKac/BoltzmannSoftUniqueness.lean) identifies solutions pointwise on their common time interval from almost everywhere agreement at time zero. The bounds and temperatures of the two solutions can differ. The proof uses [the same particle density](../FengWangKac/BoltzmannEntropyUniqueness.lean) in the two entropy estimates. Each $k$-particle marginal has $L^1$ error at most $\sqrt{2k(e^{Ct}-1)/N}$.

### Angular cancellation and the time integral

The following steps apply throughout $-3<\gamma\le0$.

1. [Taylor estimates](../FengWangKac/BoltzmannSoftTaylor.lean) for the relative profile, the [mirrored product](../FengWangKac/BoltzmannProductMirror.lean) and the [log gain ratio](../FengWangKac/BoltzmannSoftRatio.lean) give [angular cancellation](../FengWangKac/BoltzmannSoftCancellation.lean) with a factor $r^2\sin^2\theta$ for the paired increment. [The resulting kernel estimate](../FengWangKac/BoltzmannSoftAngleTail.lean) is $|K|\le(5L^2/m^2)\beta_2 r^{\gamma+2}$ for positive relative speed.
2. The [radial estimates](../FengWangKac/BoltzmannSoftRadial.lean) use the three-dimensional inverse-square integral on a ball. [The error in the logarithmic derivative](../FengWangKac/BoltzmannSoftError.lean) is bounded by a constant times $(1+|v|^2)$ times the discarded angular second moment, plus a constant times $\varepsilon^{\gamma+5}$.
3. A [one-coordinate Gibbs bound](../FengWangKac/BoltzmannLinearGibbs.lean) controls the mean of $1+|v|^2$ by a multiple of $H_N+1$. For each fixed $N$ the [bias coefficient](../FengWangKac/BoltzmannSoftProduction.lean) is eventually at most $1/N$. A uniform instantaneous production bound $K(H_N+1/N)$ then gives the [integrated estimate](../FengWangKac/BoltzmannSoftBalance.lean) with constant $K+1$. [The limit argument](../FengWangKac/BoltzmannSoftRemoval.lean) removes the energy restriction first and the collision cutoff second.
4. [Additive centering](../FengWangKac/BoltzmannSoftAdditive.lean) proves the instantaneous bound whenever the radial factor stays bounded at small active speeds. This covers all speeds for $\gamma\ge-2$. Below that threshold the close-pair estimate is a separate step.

### Very soft potentials and the full entropy theorem

[soft_potentials](../FengWangKac/BoltzmannSoftTheorem.lean) proves the weak master equation and
$$
 H_N(t)\le \frac{\exp(Ct)-1}{N},\qquad
 C=1+\mathrm{softCost}(a,m,L,\beta_2),\qquad -3<\gamma\le0.
$$
The same file proves pointwise uniqueness on the common interval and the normalized entropy and $L^1$ rates for all $1\le k\le N$. This statement takes a regular probability solution as input. Its local construction is a separate theorem.

The [single-time estimate](../FengWangKac/BoltzmannDyadicSum.lean) covers any bounded axial rate dominated by the full kernel. The bound is independent of the total collision frequency. Write $E=H_N+1/N$.

1. [Splitting by relative speed](../FengWangKac/BoltzmannSpeedProduction.lean) preserves reversibility. The outer portion uses the additive estimate. At speeds below $\rho$ the [mean-zero projection](../FengWangKac/BoltzmannShellKernel.lean) is $O(\rho^2)$. On the shell $(\rho/2,\rho]$ the excess is bounded by $C/\rho$ and its [centered row variance](../FengWangKac/BoltzmannShellSquare.lean) by $C\rho$.
2. [Pairing both directions](../FengWangKac/BoltzmannLogSquare.lean) bounds a log flux by the square of the change in log reference density. [Invariant weights](../FengWangKac/BoltzmannMaskedFlux.lean) preserve this inequality and the entropy identity. After [angular integration](../FengWangKac/BoltzmannClosePair.lean) and [summation over unordered pairs](../FengWangKac/BoltzmannMaskSum.lean), subtracting the weighted dissipation gives an upper bound by $C\rho$ times the corresponding normalized close-pair count.
3. [The innermost ball](../FengWangKac/BoltzmannTinyProduction.lean) is treated in one step when $N\rho^4\le1$. The [two-label entropy bound](../FengWangKac/BoltzmannCloseProbability.lean) gives close-pair probability at most $2H_N+C\rho^3$. The centered empirical mean has [second moment](../FengWangKac/BoltzmannMeanSquare.lean) at most $CE$ after division of the projection by $\rho^2$.
4. For $N\rho^4\ge1$, write $\rho=r^4$, $q=r^{10}$. The maximal fraction $M$ of particles in a closed ball of radius $\rho$ is [attained](../FengWangKac/BoltzmannBallCount.lean) and [measurable](../FengWangKac/BoltzmannOccupancy.lean). [Conditioning on a sample center](../FengWangKac/BoltzmannRowCount.lean) bounds $\mathbb E_G e^{2NM}$ by $N e^{2+CN\rho^3}$ under the product law. The [explicit threshold](../FengWangKac/BoltzmannClusterScale.lean) yields [a tail bound](../FengWangKac/BoltzmannRareCluster.lean) of $e^{-Ns}/4$ for $s\ge q$. [Localized Gibbs](../FengWangKac/BoltzmannNormalizedGibbs.lean) gives $\mathbb E_F[M\mathbf1_{\{M\ge q\}}]\le5E/4$.
5. The [two-sample square sum](../FengWangKac/BoltzmannShellPool.lean) controls the centered kernel divided by $r$ on $M\le2q$. [Localization](../FengWangKac/BoltzmannSparseStatistic.lean) bounds the sparse contribution by $CrE$. In the complementary term the [empirical projection](../FengWangKac/BoltzmannShellMean.lean) costs $Cr^3 E$. [Omitting the two labels](../FengWangKac/BoltzmannCrowding.lean) makes each weight collision-invariant at a [cost](../FengWangKac/BoltzmannMaskPrice.lean) of $Cr^2 E$. The [weighted close pairs](../FengWangKac/BoltzmannCrowdedPairs.lean) then contribute at most $Cr^4 E$ after dissipation.
6. The four [intermediate contributions](../FengWangKac/BoltzmannShellProduction.lean) are summable with ratio $2^{-1/4}$. [Finite induction](../FengWangKac/BoltzmannDyadicScale.lean) stops at the first sufficiently small ball. The previously proved time integral and cutoff limits finish the argument.

## Local existence for very soft potentials

### Fixed-angle estimates

The [uniform frame](../FengWangKac/BoltzmannFrameLaw.lean) has probability Haar measure on the full orthogonal group. Two [frame averages](../FengWangKac/BoltzmannFramePair.lean) agree if their ordered pairs have the same Gram matrix, including linearly dependent pairs. [Disintegration](../FengWangKac/BoltzmannFrameSurface.lean) separates the angle from the frame. The [angular marginal](../FengWangKac/BoltzmannScatteringMeasure.lean) has second sine moment $\beta_2$, even when its total mass is infinite. The [sampling formula](../FengWangKac/BoltzmannSampling.lean) recovers the original collision measure at each fixed incoming velocity. The factor $4\pi$ belongs to the measure of radii.

In the [gain transformation](../FengWangKac/BoltzmannFrameGain.lean) the new partner is $y=w'$. The transverse displacement $d$ satisfies $v'=v+d$ and $w=y+d$. [Radial dilation](../FengWangKac/BoltzmannRadialLaw.lean) gives the factor $J=\cos(\theta/2)^{-3-\gamma}$. For $-3<\gamma\le-2$, [half-angle estimates](../FengWangKac/BoltzmannHalfAngle.lean) give $1\le J\le2$ and $|J-1|\le2\sin^2\theta$.

[Translated moments](../FengWangKac/BoltzmannSpinMoment.lean) are uniform in the incoming velocity. The kernel is integrable at the origin and bounded at infinity after multiplication by $1+r^2$. The proof uses [both endpoints](../FengWangKac/BoltzmannRecoilMoment.lean) of the displacement. Each [ordered derivative](../FengWangKac/BoltzmannHermite.lean) of $M_a$ is a polynomial times $M_a$. A common [majorant](../FengWangKac/BoltzmannFactorBounds.lean) controls the factors $P$, their first two derivatives within distance one and $P^2/M_a$. The [weighted Taylor estimate](../FengWangKac/BoltzmannFactorTaylor.lean) uses the local Hessian for $|d|\le1$ and the endpoint bounds for $|d|>1$.

For $A$ with two bounded derivatives and $B$ bounded and continuous, [fixedIncrement_low](../FengWangKac/BoltzmannFixedIncrement.lean) proves
$$
\left|\int r^\gamma P(w)\big[A(v') B(w')-A(v) B(w)\big]\,dw\,d\omega\right|
\le C \sin^2\theta.
$$
The [linear term cancels](../FengWangKac/BoltzmannSpinLinear.lean) by reversing the transverse direction at fixed $y$. In particular no derivative of $B$ enters. For bounded continuous $A$, the same estimate holds after subtracting the motion term with integrand $r^\gamma P(w)B(w')[A(v')-A(v)]$.

### The mixed derivative and the energy inequality

[PowerAngles](../FengWangKac/BoltzmannAngularTilt.lean) specifies the angular density on $(0,\theta_0]$ and assumes the two-sided power bound there. On this interval the density is multiplied by $(\theta/(\theta+\varepsilon))^{1+\nu}$. The kernel is unchanged outside the interval. The [regularized measure](../FengWangKac/BoltzmannGrazingMass.lean) is finite. Its [tail](../FengWangKac/BoltzmannGrazingTail.lean) satisfies
$$
J_\varepsilon(s)\le \frac{C_1}{\nu c_1}(s+\varepsilon)\beta_\varepsilon(s).
$$
The [integrated square](../FengWangKac/BoltzmannGrazingBudget.lean) of this ratio against the density is bounded by a constant times $\int_0^{\theta_0+1} s^{1-\nu}\,ds$. [Changing the order of integration](../FengWangKac/BoltzmannAngularTriangle.lean) and [Young's inequality](../FengWangKac/BoltzmannAngularYoung.lean) turn the angular path integral into a quadratic increment with an arbitrarily small positive coefficient.

[Ordered derivatives](../FengWangKac/BoltzmannCubic.lean) through order three define the energy $Z$. For the term involving a second derivative of $h$ on the first particle and a first derivative on the second, the [arc derivative](../FengWangKac/BoltzmannArcDerivative.lean) uses only the third derivatives already present in $Z$. The [two first differences](../FengWangKac/BoltzmannMixedVariation.lean) and radial displacement cost a second angular moment. The [transverse contribution](../FengWangKac/BoltzmannMotionLinear.lean) integrates to zero. [Integrating in both variables](../FengWangKac/BoltzmannMixedTrilinear.lean) gives $C_\delta+\delta\Gamma(v)$ for every $\delta>0$. Here $\Gamma$ uses the fixed lower bound $m$ in place of $h(w')$.

[Translation of all four velocities](../FengWangKac/BoltzmannFluxDerivative.lean) leaves the singular kernel fixed. [Local domination](../FengWangKac/BoltzmannFluxDomination.lean) justifies [differentiation under the integral](../FengWangKac/BoltzmannTrilinearDerivative.lean). The [ordered product rule](../FengWangKac/BoltzmannTermRule.lean) retains the principal motion and bounds all remaining terms. For any pointwise upper bound $R$ on $Z$, [PowerAngles.jet_estimate](../FengWangKac/BoltzmannJetRate.lean) proves
$$
2\sum_{|I|\le3}\partial_I h\,\partial_I Q_\varepsilon(h)
+\tfrac12\Gamma \le \Lambda_\varepsilon (R-Z)+C.
$$
Only the frequency bound $\Lambda_\varepsilon$ depends on the angular regularization. No maximum needs to be attained.

### A conservative solution and the local entropy estimate

[local_existence](../FengWangKac/BoltzmannLocalExistence.lean) takes $-3<\gamma\le-2$, the power assumption above and a probability density $f_0=M_a h_0$ with $a>0$. The profile has a positive lower bound and bounded continuous derivatives through order three, including order zero. Uniform continuity of the third derivatives is unnecessary for this construction. The result supplies a positive time $T$, two uniform bounds $m,L$ and a solution on $[0,T]$ with $h_t=f_t/M_a\ge m$ and bounded $C^2$ norm. It conserves mass, momentum and energy.

The proof uses [explicit Euler steps](../FengWangKac/BoltzmannForwardStep.lean). The step size depends on the regularization and tends to zero. The [common time interval](../FengWangKac/BoltzmannLocalData.lean) depends only on the initial bounds and the kernel. [Induction on the grid](../FengWangKac/BoltzmannCubicGrid.lean) controls the square of the Euler increment and preserves the lower bound. The [time integral](../FengWangKac/BoltzmannDiscreteIntegral.lean) is exact at grid points and has error at most $C\varepsilon$ between them.

A [single subsequence](../FengWangKac/BoltzmannGridLimit.lean) converges at every space-time point. [Taylor remainders](../FengWangKac/BoltzmannJetLimit.lean) identify derivative limits along a finer ultrafilter at each time. The [bounded second derivatives](../FengWangKac/BoltzmannCubicLimit.lean) are continuous in velocity. The integration steps use the original sequence. Dominated convergence applies first to the [fixed-angle increment](../FengWangKac/BoltzmannIncrementLimit.lean), then to the [angular integral](../FengWangKac/BoltzmannProfileLimit.lean) with the second sine moment, and finally to the [time integral](../FengWangKac/BoltzmannProfileEquation.lean).

The [regularized angular kernel](../FengWangKac/BoltzmannTiltedKernel.lean) has finite angular mass. [Absolute flux control](../FengWangKac/BoltzmannImpactFlux.lean) justifies testing the unbounded collision frequency against every collision invariant integrable under $M_a$. [Reversal and exchange](../FengWangKac/BoltzmannInvariantFlux.lean) give [exact conservation](../FengWangKac/BoltzmannGridInvariant.lean) on the grid. Gaussian domination gives [the same moments](../FengWangKac/BoltzmannLocalMoments.lean) in the limit. The [operator identity](../FengWangKac/BoltzmannProfileOperator.lean) identifies the limit with the reflected formulation of the original Boltzmann equation pointwise.

[local_entropy](../FengWangKac/BoltzmannLocalTheorem.lean) constructs the continuum solution before quantifying over $N$. For every $N\ge2$ it supplies a weak master solution, the estimate $H_N(t)\le(e^{Kt}-1)/N$ and the entropy and $L^1$ bounds for every marginal up to time $T$. The same file proves uniqueness on the common interval with any other regular solution having the same data almost everywhere.

## Small velocity changes

[small_changes](../FengWangKac/BoltzmannSmallChanges.lean) proves the estimate of Section 9 for $-3<\gamma\le-2$ under the angular power bounds with $0<\nu<2$. The reference [LogSlice](../FengWangKac/BoltzmannLogControl.lean) may have different Gaussian exponents in its upper and lower bounds. The logarithmic gradient grows at most linearly, with local Lipschitz constant at most $L(1+R^2)$ on the ball of radius $R$. The stated Hessian bound implies this condition. For any bounded-frequency portion of the kernel supported on $r\theta\le1$ and any symmetric state bounded above and away from zero on the energy sector and vanishing off it, the result is
$$
\mathcal J_W\le C_*(H_N+1/N).
$$
The sector is $\sum_i(1+|v_i|^2)\le K N$. The choice of $C_*$ precedes the frequency cutoff, the state, $N$ and the reference slice.

### The diagonal and the energy bands

Write $M=1+|v|^2+|w|^2$. The proof splits off $r\le1$ with $M^2r^{\gamma+3}\le1$. In this region the two energy factors fit into the radial powers in the [diagonal estimates](../FengWangKac/BoltzmannDiagonalProduction.lean). The shell argument for soft potentials applies with logarithmic bounds required only on the support of each rate.

Outside this region use $m\le M<2m$ with $m=2^j$. Mark a velocity if $4(1+|v|^2)\ge m$. At least one velocity is marked. If $64r^2\le m$, both are marked. In the separated case the angular moment of order $2-2s$ is finite for $s=(2-\nu)/4$. This yields the [saving](../FengWangKac/BoltzmannSeparatedEnergy.lean) $m^{-s}$. The [band estimates](../FengWangKac/BoltzmannBandBounds.lean) distinguish the absolute excess, its negative part and the angular integral of the squared logarithmic increment.

Set $t=e^{-\delta m}$ with $\delta=a/128$, where $a$ is the upper Gaussian decay exponent. The reference probability of a mark is at most $B t^{16}$. The [empirical fraction](../FengWangKac/BoltzmannHighCount.lean) $Z$ has an explicit exponential moment under the product law. If $Nt^8\ge1$, use $q=(1+4B/\delta)t^4$. The [exceptional set estimate](../FengWangKac/BoltzmannHighRare.lean) controls the expectation of $Z$ on $Z\ge q$ under the particle law by $C(H_N+1/N)/m$. On $Z\le 2q$ the [weight for the squared centered kernel](../FengWangKac/BoltzmannBandWeight.lean) gives the row and double-sum bounds for the [localized entropy estimate](../FengWangKac/BoltzmannBandStatistic.lean). When $Nt^8\le1$ the exponential moment controls $Z$ everywhere.

The [mask](../FengWangKac/BoltzmannHighMask.lean) omits the colliding labels, so it is invariant under the collision. The deletion changes $Z$ by at most $2/N$. The [masked dissipation](../FengWangKac/BoltzmannMaskedSquare.lean) pays for the squared logarithmic increment. The fraction of [doubly marked pairs](../FengWangKac/BoltzmannHighPairs.lean) in the production normalization is at most $Z^2$, and $mZ\le4K$ on the sector. The [one-band result](../FengWangKac/BoltzmannBandProduction.lean) is $C m^{-s}(H_N+1/N)$ in both regimes.

The [finite iteration](../FengWangKac/BoltzmannEnergyIteration.lean) keeps an explicit remainder. Above the last band the particle-pair kernel eventually vanishes on the sector. Its reference projection can still involve an arbitrarily fast partner. The [Gaussian tail estimate](../FengWangKac/BoltzmannEnergyRemainder.lean) sends this contribution to zero at fixed cutoff, so the [sum](../FengWangKac/BoltzmannEnergySum.lean) has a constant independent of that cutoff.

## The integrated gain criterion

[LogSolution](../FengWangKac/BoltzmannLogSolution.lean) is a solution of the reflected Boltzmann equation in pointwise time-integrated form, with probability, two Gaussian bounds and logarithmic derivative bounds uniform on $[0,T]$. [integrated_gain_rate](../FengWangKac/BoltzmannVerySoftInverse.lean) assumes the square gain is integrable in the velocity pair for almost every time and
$$
\int_0^T\left(\int\frac{A_{W_*}(v,w)^2}{f_t(v)f_t(w)}\,dv\,dw\right)^{1/2}dt<\infty,
\qquad W_*=\mathbf1_{\{r\theta>1\}}W_{\rm full}.
$$
It proves the weak master equation and $\sup_{0\le t\le T}H_N(t)\le K/N$. The [finite-time bounds](../FengWangKac/BoltzmannFiniteRate.lean) also give $H_j\le K/N$ and $L^1$ distance at most $\sqrt{2jK/N}$ for every $1\le j\le N$.

[very_soft_inverse](../FengWangKac/BoltzmannVerySoftInverse.lean) deduces this conclusion for $A<2a$, with $c e^{-A|v|^2}\le f_t(v)\le C e^{-a|v|^2}$. It chooses the constant before the reference solution and $N$. Both results take a solution on $[0,T]$ as input. The existence theorem for Maxwellian data with a regular profile is separate.

* The [frequency bound](../FengWangKac/BoltzmannLargeChanges.lean) uses $r\theta>\tau>0$ and $\gamma+2\le0$. [Gain comparison](../FengWangKac/BoltzmannLargeGain.lean) and the conditional square-root estimate give an integrable coefficient multiplying $H_N+1/N$.
* The [cutoff error](../FengWangKac/BoltzmannSectorError.lean) uses $e^x-1-x\le x^2(1+e^x)$ to retain Gaussian upper bounds at both endpoints of a collision. [Radial integration](../FengWangKac/BoltzmannWeightedRadial.lean) gives uniform control of the density equation. On a fixed energy sector the lower Gaussian bound then controls the logarithmic error.
* [ProductionBudget.balance](../FengWangKac/BoltzmannProductionBudget.lean) integrates a production bound with a time-dependent coefficient and an optional source. The [logarithmic chain rule](../FengWangKac/SharpPowerLog.lean) applies directly to an integral primitive. The [exact flow restriction](../FengWangKac/BoltzmannBoundedSector.lean) identifies the conditioned part. [ProductionBudget.entropy](../FengWangKac/BoltzmannBudgetLimit.lean) restores the high-energy part, then uses lower semicontinuity at fixed particle number.

## Time integral of the large-change information

[integrated_information](../FengWangKac/BoltzmannInformationTime.lean) proves the second inequality of the fourth-root theorem for all $R\ge1$. Write $W$ for the part of the cutoff kernel with $r\theta>1$, $A(v,w)$ for its angularly averaged outgoing mass and $a(v)=\int A(v,w)\,dw$. The [quotient](../FengWangKac/BoltzmannGainQuotient.lean) uses the full marginal, including energies above $R^2$, and vanishes at zero denominator. The result is
$$
\int_0^T S_R(t)\,dt\le C_T R^8,\qquad
S_R(t)=\int_{|v|^2+|w|^2\le R^2}\frac{A(v,w)^2}{a(v)f_t(w)}\,dv\,dw .
$$
It requires no relation between the two Gaussian exponents.

* The [time estimate](../FengWangKac/BoltzmannTimeGain.lean) bounds the integral of the full large-change gain marginal divided by $f_t(v)$ by $C_T(1+|v|^2)$. The [comparison](../FengWangKac/BoltzmannMarginalRatio.lean) uses the logarithmic derivative of the density and the lower estimate for the complementary collision term.
* The [outward ball](../FengWangKac/BoltzmannOutwardBall.lean) has radius $1/(2R)$ and lies within distance $1/R$ of $w$. Relative speed never decreases there. [Transporting scattering directions](../FengWangKac/BoltzmannNearCollision.lean) keeps the scattering angle fixed. The comparison $A(v,w)\le C R^3 a(v)$ therefore works with the same angular, speed and large-change cutoffs on both sides.
* After exchanging the labels, the [common bound](../FengWangKac/BoltzmannInformationBound.lean) uses the full large-change rate on the ball of radius $R$. It controls all particle cutoffs pointwise in time, with $R^3$ from the local comparison and $R^5$ from the ball integral of $1+|w|^2$.

## The fourth-root theorem and the finite-time logarithmic rate

[very_soft_logarithmic](../FengWangKac/BoltzmannLogarithmicRate.lean) proves for every admissible reference solution on $[0,T]$ and every $N\ge2$
$$
\sup_{0\le t\le T}H_N(t)\le K_T\frac{(1+\log N)^4}{N}.
$$
The particle solution starts from the full product density and satisfies the weak master equation. The same theorem gives the normalized entropy bound for every nonempty marginal and the corresponding $L^1$ bounds. It chooses $K_T$ before the solution and $N$, given the angular law, the Gaussian and logarithmic derivative constants and the time horizon. The regular reference solution is an input. Construction for general data and the shorter-time estimate are separate questions.

The [fourth-root theorem](../FengWangKac/BoltzmannFourthTheorem.lean) combines the time estimate above with the fixed-time bound
$$
\mathcal J_W\le 6M H_N+M e^{-a R^2/4}+\frac{2M+256S_R(t)}{N}.
$$
The proof retains a full [one-coordinate penalty](../FengWangKac/BoltzmannFourthRoot.lean). For the conditional likelihoods $s(v)$ and $q(v,w)$ relative to $f$ and $f\otimes f$, respectively, set
$$
d=\int a_W(v)(\sqrt{s(v)}-1)^2\,dv.
$$
The [increment identity](../FengWangKac/BoltzmannPenaltyIncrement.lean) expresses the increase in its conditional mean upon observing $w$ as the integral of
$$
a_W(v)f(w)\frac{(\sqrt{q(v,w)}-\sqrt{s(v)s(w)})^2}{\sqrt{s(v)}}.
$$
Support of the marginal law resolves the zero denominator. The [identification on sections](../FengWangKac/BoltzmannSectionPenalty.lean) uses the actual conditional densities. The proof integrates an explicit formula for the weighted penalty before choosing representatives on each section.

* The [tail test](../FengWangKac/BoltzmannFourthFlux.lean) uses the energy threshold $1+E\le R^2$ for the fourth root. Above it, a reversal difference cancels after integration and a Gaussian exponential moment pays for the logarithms. The penalty always uses the full gain marginal.
* [Young's inequality](../FengWangKac/BoltzmannFourthYoung.lean) charges the low-energy gain error to the penalty increment and $S_R$. The [conditional recursion](../FengWangKac/BoltzmannGainDebit.lean) also has a coarse version for the last two labels.
* The [induction](../FengWangKac/BoltzmannFourthInduction.lean) uses every prefix up to two remaining labels. With $l+1$ labels left, the weight on twice the production is $l(l+1)/2$, and the weight on $d$ is $l^2/4$. The one-coordinate entropy of the conditional law absorbs the mutual information increments. This implements decreasing weights without a separate choice of a random prefix.
* The [radius](../FengWangKac/BoltzmannLogRadius.lean) satisfies $R^2=(1+4/a)(1+\log N)$. Its exponential tail is at most $1/N$. [log_budget](../FengWangKac/BoltzmannLogBudget.lean) adds the small-change bound and uses the common time-integrable source to remove the cutoffs.

## Short-time entropy and dissipation

The [short-time theorem](../FengWangKac/BoltzmannShortEntropy.lean) in Section 12 starts from the full product of a single [logarithmically controlled density](../FengWangKac/BoltzmannLogControl.lean) $h$. There is no continuum evolution hypothesis. Let $X_t$ be the particle law for any bounded reversible rate $W$ dominated by the full very soft kernel. For $0\le t\le 1$ the result is
$$
\frac{D(X_t\mid h^{\otimes N})}{N}+\int_0^t d_W(X_s)\,ds
\le C_*t.
$$
Here $C_*$ depends only on the upper Gaussian bound, the derivative constant and the second angular moment. [Symmetrization](../FengWangKac/BoltzmannSymmetricLoss.lean) identifies $d_W$ with the manuscript's dissipation divided by $N$, including the $1/2$ from reversing the jumps. The [entropy bound alone](../FengWangKac/BoltzmannShortDrop.lean) passes to the noncutoff solution.

* The [particle carré du champ](../FengWangKac/BoltzmannParticleCarre.lean) uses the same normalization. For any dominated reversible subrate $W'\le W$ and bounded measurable observable, [dissipation_cs](../FengWangKac/BoltzmannDissipationCS.lean) bounds the time-integrated drift per particle by twice the square root of the product of the integrated dissipation and the integrated mean carré du champ. The proof optimizes an inequality valid for every real test multiplier, including when either quadratic coefficient vanishes.
* The [weighted estimates](../FengWangKac/BoltzmannShortWeight.lean) use the exponent $d=-2-\gamma$ and the empirical moment of $(1+|v|^2)^{1+d/2}$. The [coupled inequalities](../FengWangKac/BoltzmannShortBalance.lean) and [Gronwall estimate](../FengWangKac/BoltzmannShortGronwall.lean) first apply on invariant energy sectors. Subtracting the standard Maxwellian logarithm leaves every collision increment unchanged.
* [Scaling the entropy](../FengWangKac/BoltzmannPortionEntropy.lean) retains the exact correction from conditioning. The [initial moment](../FengWangKac/BoltzmannPortionMoment.lean), both endpoint entropies and the [integrated loss](../FengWangKac/BoltzmannLossLimit.lean) converge as the sectors exhaust the state space. The [two Gaussian barriers](../FengWangKac/BoltzmannProductBarriers.lean) supply integrable bounds for the limit at fixed $N,W$. This also proves that the thermal entropy drop equals the time integral of the collision dissipation.

## Matching lower bound and packet geometry

[Packets.logarithmic_obstruction](../FengWangKac/BoltzmannPacketCriterion.lean) proves the lower bound from two one-particle estimates. It uses the unconditioned initial product. If $R=1000^j$, put $m=\exp(-R^2)$ and $q=t m^2 R^\gamma$. The estimates are required for all sufficiently large $j$.

* **InputBounds** requires mass at least $\alpha m$ in each of two open $1/R$ neighborhoods of the axial segment $[19R/20,R]e_1$ and the point $-Re_1$. The initial mass at distance at least $R/2$ from the axis must be at most $\exp(-16\cdot1000^2 R^2)$.
* **Concentration** requires the reference probability to give at most $M q$ to a transverse region and at most $M q/R^6$ to each closed ball of radius $144/R$ with center in that region. The time window runs from $\exp(-16\cdot1000^2 R^2)$ to $\exp(-12R^2)$.

The conclusion holds for every sufficiently large population, including infinite relative entropy. For finite density pairs, the normalized version reads
$$
H_N(t_N)\ge c\frac{(\log N)^3}{N},\qquad
0<t_N\le \min\{N^{-5/6},(\log N)^{(6-\gamma)/2}N^{-7/8}\}.
$$
The [scale selection](../FengWangKac/BoltzmannPacketIndex.lean) uses the first threshold strictly above $\log N$. The [times](../FengWangKac/BoltzmannPacketTime.lean) tend to zero and satisfy $Nq=\delta R^6$. The [choice of $\delta$](../FengWangKac/BoltzmannPacketTrade.lean) keeps the accidental matches below half the guaranteed gain. These conclusions concern a sequence of shrinking times.

### How the two estimates enter

1. The [finite matching partition function](../FengWangKac/BoltzmannMatching.lean) gives an [exponential moment](../FengWangKac/BoltzmannMatchingExponential.lean) for the maximum matching under any product law. The factorization uses only disjoint endpoints. [Deletion and insertion](../FengWangKac/BoltzmannMatchingDeletion.lean) control changes at two labels and give an increment of at least one for a new edge between isolated vertices.
2. A product mollifier smooths the matching number. The [collision increment estimate](../FengWangKac/BoltzmannMatchingJump.lean) uses first and mixed second finite differences in the two affected variables. It retains the factor $\min(r,1)$ needed at small relative speed. The [rare-velocity estimate](../FengWangKac/BoltzmannMatchingRare.lean) and Section 12 bound the [small-change drift](../FengWangKac/BoltzmannMatchingSmall.lean) per particle by $C R^2t^{3/2}$.
3. The [angular belt](../FengWangKac/BoltzmannPacketBelt.lean) uses scattering cosine in $[0,1/4)$ relative to the incoming direction. We use open tubes around both output orders with absolute axial cosine at most $1/2$. [Every selected collision](../FengWangKac/BoltzmannPacketHit.lean) produces an edge even after smoothing. The [integrated creation rate](../FengWangKac/BoltzmannPacketCreation.lean) is at least $3^\gamma R^\gamma$ times the positive angular mass of the belt. This selection also works for any fixed large-change threshold below $R/2$.
4. [Recovering the axial input](../FengWangKac/BoltzmannPacketInverse.lean) from the first velocity gives a [fiber diameter](../FengWangKac/BoltzmannPacketFiber.lean) of at most $144/R$ for the enlarged tube. The [product estimate](../FengWangKac/BoltzmannPacketProduct.lean) is then $M^2q^2/R^6$ by integration over the first coordinate.
5. [Matching.Pattern.full_trade](../FengWangKac/BoltzmannMatchingTrade.lean) passes the observable through the collision cutoff limit and applies the entropy variational bound. The [time-window estimates](../FengWangKac/BoltzmannPacketGain.lean) absorb the losses from the initial pair comparison, rare velocities and the small-change drift.

The criterion separates the matching argument in Section 13 from the construction of the initial density and the short-time reference bounds in Section 11. The latter estimates remain hypotheses of the criterion.

### The weak equation supplies the concentration estimates

[DensityStart.lower](../FengWangKac/BoltzmannPacketData.lean) now derives the two reference bounds. It uses an essentially bounded probability density on a positive time interval, the time-integrated weak equation for smooth compactly supported tests and an $L^1$ increment bounded by $Lt$. The initial equality may hold almost everywhere. Weak continuity is unnecessary for this implication. The remaining data hypothesis is a property of the initial measure alone.

* The [weak angular operator](../FengWangKac/BoltzmannPacketWeak.lean) uses reflection about the incoming direction before integration. Its absolute value is bounded by $\|D^2\psi\|_\infty\beta_2 r^{\gamma+2}$ off the diagonal. The [uniform row bound](../FengWangKac/BoltzmannPacketRows.lean) permits replacing the two factors separately. The [first variation formula](../FengWangKac/BoltzmannPacketDensityStart.lean) has error at most $2\|D^2\psi\|_\infty C_{\rm row} L t^2$.
* The [smooth majorants](../FengWangKac/BoltzmannPacketCovers.lean) cost at most $C R^2$ in Hessian norm and vanish below transverse speed $7R/10$. From retained inputs, reaching this region requires [opposite packets](../FengWangKac/BoltzmannPacketSelection.lean), relative speed at least $R$ and scattering cosine at most $19/20$ on the folded angular support. The [positive variation](../FengWangKac/BoltzmannPacketVariation.lean) is bounded by the rate of hits in the two output coordinates.
* The [cap estimate](../FengWangKac/BoltzmannPacketCapArea.lean) follows by moving the center along a [latitude](../FengWangKac/BoltzmannPacketLatitude.lean), applying rotation invariance and [integrating over a transverse coordinate](../FengWangKac/BoltzmannPacketCapAverage.lean). For a ball of radius $A/R$ the angular factor costs $O_A(R^{-4})$. The [admissible interval](../FengWangKac/BoltzmannPacketLocation.lean) of axial locations in velocity units has length at most $20(A/R+|\xi|+|\eta|)$. Normalized length measure and [the first moments of the offsets](../FengWangKac/BoltzmannPacketTriple.lean) give the other $O_A(R^{-2})$.
* [Split](../FengWangKac/BoltzmannPacketSplit.lean) decomposes the initial law exactly into a central measure, two translated packet measures with a common offset law and an exceptional measure of mass at most $M\exp(-40R^2)$. [AtScale](../FengWangKac/BoltzmannPacketData.lean) also requires the two input lower bounds and a transverse tail at most $\exp(-20\cdot 1000^2 R^2)$. All three [error terms](../FengWangKac/BoltzmannPacketErrors.lean) together cost at most $q/R^6$ for all sufficiently large scales throughout the chosen window.

### A single Schwartz datum for the lower bound

[Packets.logarithmic_lower](../FengWangKac/BoltzmannPacketTheorem.lean) chooses a strictly positive Schwartz probability density $f$ of mean zero and energy three **before** the parameters of the collision law. For each very soft kernel with the stated two-sided power law on $(0,\pi/2]$, the bound holds for every [DensityStart](../FengWangKac/BoltzmannPacketDensityStart.lean) from $f$. In the extended relative entropy convention the conclusion is
$$
\frac{1}{N}D(F_{N,t_N}\mid f_{t_N}^{\otimes N})\ge c\,\frac{(\log N)^3}{N}.
$$
The [times](../FengWangKac/BoltzmannPacketLower.lean) are positive, tend to zero and satisfy both upper bounds above. The statement for densities with finite logarithmic integrals is `Example.normalized`. The weak solution is quantified as an input. The construction of a local solution from this particular datum is a separate question from the lower bound.

The [construction](../FengWangKac/BoltzmannPacketCandidate.lean) uses the same packet shapes and locations as in Section 11. It absorbs the individual normalizing factors into the packet masses, with a common positive coefficient and uniform upper and lower bounds. It also starts the geometric sequence at $R=1$. For $B=10^{14}$ and $R=1000^j$ the offset density at scale $R$ is
$$
\varepsilon e^{-R^2}R^3 \exp\bigl(-B|x|^2-\sqrt{1+R^2|x|^2}\bigr).
$$
Each scale contributes two copies, one translated by $-Re_1$ and the other averaged along $[19R/20,R]e_1$. All [derivatives](../FengWangKac/BoltzmannPacketSchwartz.lean) pass through the integral over scales and centers using a [summable weight](../FengWangKac/BoltzmannPacketTailSites.lean). The [far-center estimate](../FengWangKac/BoltzmannPacketRemote.lean) and a central Gaussian give [relative derivative bounds](../FengWangKac/BoltzmannPacketRelative.lean). The logarithmic gradient grows at most linearly and the [Hessian](../FengWangKac/BoltzmannPacketSlice.lean) at most quadratically.

For exact centering and energy normalization we adjust the Gaussian core. Before final normalization, let $m,z,E$ be the [mass, momentum and energy of the packets](../FengWangKac/BoltzmannPacketBudget.lean), chosen with $m,|z|,E\le 1/8$. Add four Gaussians of temperature $a=1/(2B)$ and mass $1/4$ each, centered at $0,-4z,\pm se_1$ with
$$
s^2=2\bigl(3(1+m)-E-3a-4|z|^2\bigr).
$$
Dividing by $1+m$ gives the [required moments](../FengWangKac/BoltzmannPacketBalance.lean). This construction keeps the original velocity coordinates in the collision estimates.

[The law of the mixture](../FengWangKac/BoltzmannPacketLaw.lean) agrees exactly with the sum of translated offset laws and the Gaussian core. The [inner balls](../FengWangKac/BoltzmannPacketOffsetLower.lean) supply the mass in each input region. The [transverse tail](../FengWangKac/BoltzmannPacketTransverse.lean), the [estimates for all other scales](../FengWangKac/BoltzmannPacketOtherScales.lean) and the [truncation of current offsets](../FengWangKac/BoltzmannPacketTruncation.lean) prove the required [decomposition](../FengWangKac/BoltzmannPacketSelected.lean). Thus [example_exists](../FengWangKac/BoltzmannPacketExample.lean) supplies all the initial-data hypotheses of the criterion.

### Retaining only large changes

[Packets.retained_collisions](../FengWangKac/BoltzmannPacketCorollary.lean) proves the corollary at the end of Section 13. The single datum above works for every fixed threshold $\tau>0$. Both equations retain the event $r\theta>\tau$. For the restricted equation the result includes a global strictly positive reference density, uniqueness of its law, and the normalized bound $H_N(t_N)\ge c(\log N)^3/N$.

* For any rate bounded in integrated frequency by $K$, use a [clock](../FengWangKac/BoltzmannUniformization.lean) of rate $L=2(1+K)$. The probability of holding is at least $1/2$. The [Markov step](../FengWangKac/BoltzmannUniformProbability.lean) permits a [global Wild expansion](../FengWangKac/BoltzmannUniformSeries.lean). Its [weak derivative](../FengWangKac/BoltzmannUniformEquation.lean) equals the original collision generator against every bounded measurable test. The [stability theorem](../FengWangKac/BoltzmannUniformStability.lean) gives uniqueness in this class.
* [Reversal and projection](../FengWangKac/BoltzmannUniformDensity.lean) preserve absolute continuity of each collision tree. The [zero-collision term](../FengWangKac/BoltzmannUniformRemainder.lean) leaves a lower bound $e^{-Lt}f_0$. The [$L^1$ modulus](../FengWangKac/BoltzmannUniformL1.lean) is $2L|t-s|$. The lower comparison also gives [finite logarithmic integrals](../FengWangKac/BoltzmannUniformEntropy.lean) for the particle law against this product.
* For tests bounded by one the [Taylor remainder](../FengWangKac/BoltzmannUniformTaylor.lean) is bounded by $6L^2t^2$. The [hit estimate](../FengWangKac/BoltzmannUniformResponse.lean) needs only domination by the full collision kernel. On the particle side [the single-rate comparison](../FengWangKac/BoltzmannPacketSingleGain.lean) uses the integrated drift for the whole retained generator. The belt events are retained once $R>2\tau$. [Example.threshold_rate](../FengWangKac/BoltzmannPacketThresholdRate.lean) gives the normalized inequality with both time bounds.

### Second moment of the matching reference

Section 14 uses an unnormalized matching density $\mathcal R$ at a fixed time. Write $h$ for the initial velocity density and $Q=A_R/(h\otimes h)$ for a bounded, symmetric, nonnegative [pair likelihood](../FengWangKac/BoltzmannMatchingTilt.lean) of mean one. Let $a_R$ be the first marginal of $A_R$ and $g=(1-\tau)h+\tau a_R$. The [Lebesgue density](../FengWangKac/BoltzmannTiltPartition.lean) is

$$
\mathcal R(X)=e^{N\tau/2}(1-\tau)^N h^{\otimes N}(X)
  \sum_M\prod_{\{i,j\}\in M}\frac{\tau Q(X_i,X_j)}{N(1-\tau)^2}.
$$

[Tilt.Law.logarithmic_moment](../FengWangKac/BoltzmannTiltSecondMoment.lean) proves $\log\int\mathcal R^2/g^{\otimes N}\le C(L)R^6$ for $N\ge1$, $R^2\ge1+\log(N+1)$, $0\le\tau\le1/2$, and $8\tau B\le1$. The [local comparison](../FengWangKac/BoltzmannTiltComparison.lean) requires $Q(v,x)\le B$ for $|x|>2R$ and $Q(v,x)\le e^{LR|x-y|}Q(v,y)$ for $|x|,|y|\le2R$. The [entropy comparison](../FengWangKac/BoltzmannTiltEntropy.lean) gives

$$
D(F\mid g^{\otimes N})\le 2D(F\mid\mathcal R)+C(L)R^6.
$$

The second entropy uses the integral of $F\log(F/\mathcal R)$ with no mass correction. This is the static part of the argument. The collision estimates for the particular $Q$ and the comparison along the particle dynamics are separate requirements.

The formal proof works directly with finite matching sums. It uses the following steps.

1. Under $\mu=g\,dv$ the [singleton and pair weights](../FengWangKac/BoltzmannTiltKernel.lean) are $u=(1-\tau)h/g$ and $T=\tau A_R/(g\otimes g)$. They satisfy $u+T1=1$ and $\int u\,d\mu=1-\tau$. The edge weight in the matching sum is $T/N$.
2. [Deleting one label](../FengWangKac/BoltzmannMatchingRoot.lean) and [integrating its replacement](../FengWangKac/BoltzmannDimerRefresh.lean) gives four quadratic moments. They distinguish zero, one and two marked endpoints, with the two endpoints on the same or different copies of the matching. [Induction](../FengWangKac/BoltzmannDimerPopulation.lean) proves that the ambient labels affect these moments only through their active count.
3. The [finite exponential generating functions](../FengWangKac/BoltzmannDimerSystem.lean) give a [differential inequality](../FengWangKac/BoltzmannDimerLogDerivative.lean) with open paths and even cycles. A path of length $j$ has [at most $j+1$ possible cuts](../FengWangKac/BoltzmannDimerTriangle.lean). Integration cancels this factor. The singleton row identity and [coefficient extraction](../FengWangKac/BoltzmannDimerWeight.lean) then give a [logarithmic cost](../FengWangKac/BoltzmannDimerSecondMoment.lean) at most $1+\log N+\sum_{k=1}^N H_k/(2k)$, where $H_k=\int\!\int |T^k(x,y)|^2\,d\mu(x)d\mu(y)$.
4. On rows with mass above $1/2$, [cellwise variance](../FengWangKac/BoltzmannDimerCell.lean) yields [contraction](../FengWangKac/BoltzmannDimerContraction.lean) $H_{k+1}\le(1-\delta/2)H_k+(\delta/2)\#\text{cells}$ when the kernel on each cell compares from below by a factor $\delta$. Lighter rows are controlled directly. The [measurable grid](../FengWangKac/BoltzmannDimerGrid.lean) has spacing proportional to $(1+\log k)/(LR)$. The [trace sum](../FengWangKac/BoltzmannDimerGeometry.lean) follows by telescoping in $1/(1+\log k)$. The finest grid also bounds the [first cycle](../FengWangKac/BoltzmannDimerFirstTrace.lean), giving the [sixth power of the velocity radius](../FengWangKac/BoltzmannDimerScale.lean).

## Evolution of the matching reference

[Tilt.Approx.sector_bound](../FengWangKac/BoltzmannTiltSectorPrice.lean) combines the static second moment with the collision dynamics on the conditioned low energy sector. It bounds the normalized entropy against $g^{\otimes N}$ at $\tau=LNt/(N-1)$ by the explicit quantity `sectorPrice`. Here $L$ is the clock intensity and the pair likelihood $Q$ is fixed throughout the comparison.

* [Bounded collisions](../FengWangKac/BoltzmannTiltBounded.lean) use a reversible clock with holding. The [approximation hypothesis](../FengWangKac/BoltzmannTiltApprox.lean) bounds the logarithm of the true clock likelihood divided by $Q$. An error $\varepsilon$ on the ball and a linear energy penalty outside it suffice. [Deleting the two colliding labels](../FengWangKac/BoltzmannTiltDeletion.lean) produces the term canceled by the derivative of the matching polynomial.
* [Small changes](../FengWangKac/BoltzmannTiltSmallFlux.lean) are split at $1+E=2+R^2$. Below this threshold, Section 9 controls the centered part and [one-particle Pinsker](../FengWangKac/BoltzmannTiltMarginal.lean) controls the mean. Above it, the [thermal flux identity](../FengWangKac/BoltzmannTiltThermalFlux.lean) and [squared log increment](../FengWangKac/BoltzmannTiltTailCarre.lean) reduce the error to a quadratic tail with a factor of order $\sqrt N$ on the sector. The estimates use the angular second moment and do not grow with the total frequency of the small jumps.
* For the matching correction, [the incident edges](../FengWangKac/BoltzmannTiltMotion.lean) are grouped by how the two colliding labels are occupied. The [square estimate](../FengWangKac/BoltzmannTiltCarreMean.lean) retains the expected occupied fraction. [Thermal dissipation](../FengWangKac/BoltzmannTiltDrift.lean) then pays for its drift. This step assumes the finite difference estimates in [SmallMotion](../FengWangKac/BoltzmannTiltCarre.lean).
* The [time dependent test formula](../FengWangKac/BoltzmannTiltMovingBalance.lean) differentiates the restricted observable in $L^2$ and integrates the scalar derivative up to both endpoints. The [exact entropy balance](../FengWangKac/BoltzmannTiltBalance.lean) yields an [integrated comparison](../FengWangKac/BoltzmannTiltAction.lean) with separate error scales for approximation and entropy dissipation.

The comparison works for any decomposition of the bounded cutoff rate meeting these conditions.

## A uniform short-time criterion

[The criterion](../FengWangKac/BoltzmannTiltCriterion.lean) is conditional. It reduces the remaining argument for a log-controlled initial density to the construction of a family of pair likelihoods and the comparison of their one-particle mixtures with the prescribed solution. The target has a positive Gaussian lower bound. For each sufficiently large population a single likelihood must work on the whole interval $0\le t\le\min(T,N^{-5/6})$.

* [The cutoff comparison](../FengWangKac/BoltzmannTiltUniformMixture.lean) passes the matching estimate to the non-cutoff particle solution. The assumptions on a trial include a uniform Gaussian upper bound for the partner density, a spatial comparison on the logarithmic ball, control outside it, a bound on finite differences, and approximations of the cutoff collision update.
* [The reference error](../FengWangKac/BoltzmannTiltRenyiError.lean) splits the difference of the two probability densities into a relative term and a nonnegative integrable remainder. [A scalar estimate](../FengWangKac/BoltzmannTiltRenyiGap.lean) subtracts the linear part of the Rényi integrand. Mass equality cancels that part after integration. This makes the relative error enter quadratically. A higher Gaussian moment controls the region of large likelihood ratios.
* The permitted relative coefficient is $N^{-770/960}$ and the remainder has integral at most $N^{-979/960}$. [The finite population argument](../FengWangKac/BoltzmannTiltFinite.lean) absorbs the finitely many smaller populations into one constant. The conclusion includes the time supremum and marginal estimates with a common normalized entropy bound $D(1+\log N)^3/N$.

## Construction of the short-time likelihood

[The trial construction](../FengWangKac/BoltzmannTiltTrialConstruction.lean) supplies the pair input to the criterion for every sufficiently large $N$. The only hypotheses on the initial slice are the two Gaussian bounds, strict positivity and normalization, and the spatial log estimates in `LogSlice`. The construction uses one kernel on the entire observation interval.

* [The retained rate](../FengWangKac/BoltzmannTiltRetained.lean) uses $\min(r^\gamma,4r\theta^3)b(\cos\theta)$, where $r$ is relative speed. It equals the original rate when $r\theta\ge 1$ and is bounded by $4\theta^2 b(\cos\theta)$. Taking its pointwise minimum with each cutoff leaves a [small-deflection remainder](../FengWangKac/BoltzmannTiltRateSplit.lean). The [cutoff loss](../FengWangKac/BoltzmannTiltClippedError.lean) tends to zero uniformly in both incoming velocities.
* The [rotation comparison](../FengWangKac/BoltzmannTiltCoupledIntegral.lean) bounds both the gain and the reverse change of frequency. Near zero relative speed the linear profile gives an additive error. The holding probability absorbs this error and gives the [local logarithmic Lipschitz estimate](../FengWangKac/BoltzmannTiltUpdateVariation.lean).
* The [energy discount](../FengWangKac/BoltzmannTiltDiscount.lean) preserves the exact likelihood at energies at most $R^2$ and equals $1/2$ at energies at least $2R^2$. A product mollifier of scale $\delta=N^{-1/5}$ preserves symmetry. [Normalization](../FengWangKac/BoltzmannTiltRounded.lean) gives a probability law under the initial product measure. Its first marginal has a uniform [Gaussian upper envelope](../FengWangKac/BoltzmannTiltPartnerBound.lean).
* [One difference on the kernel](../FengWangKac/BoltzmannTiltMixedBound.lean) costs $\delta^{-1}$. The other uses the spatial estimate. The [two label orders](../FengWangKac/BoltzmannTiltSymmetricDifference.lean) make their sum a mixed difference and supply the extra factor of relative speed near the diagonal. This verifies [all three matching patterns](../FengWangKac/BoltzmannTiltTrialMotion.lean) with a common constant.
* The first marginal differs from the exact updated marginal in $L^1$ by at most $N^{-187/960}$. [The drift identity](../FengWangKac/BoltzmannTiltRawDrift.lean) identifies the latter with one forward step for the retained collision operator.

## The short-time cubic bound for regular solutions

[LogSolution.two_time_scales](../FengWangKac/BoltzmannCubicRate.lean) gives a single constant for the same weak particle solution in both time regimes. For $-3<\gamma\le-2$, power-law angles and a reference solution with uniform two-sided Gaussian and logarithmic derivative bounds on $[0,T]$, it proves

$$
\sup_{0\le t\le\min(T,N^{-5/6})} H_N(t)\le K(1+\log N)^3/N,
\qquad
\sup_{0\le t\le T} H_N(t)\le K(1+\log N)^4/N.
$$

The theorem includes every $N\ge2$ and the corresponding marginal estimates. There is no restriction on the ratio of the two Gaussian exponents.

* [The retained remainder](../FengWangKac/BoltzmannTiltRemainder.lean) separates an error relative to the initial density from an integrable Gaussian tail.
* [The time estimate](../FengWangKac/BoltzmannTiltForwardRemainder.lean) compares the true solution with one retained forward step. It controls the motion of the reference using the propagated bounds.
* [The choice of radius](../FengWangKac/BoltzmannTiltForwardPower.lean) gives a relative error at most $N^{-770/960}$ and an integrated error at most $N^{-985/960}$ for all sufficiently large $N$. [The transfer theorem](../FengWangKac/BoltzmannTiltForwardTransfer.lean) combines these estimates with the constructed trial likelihood.

This proves the regular case of Section 14. Applying the upper bound to a local solution from the Schwartz example without assuming propagated logarithmic derivative bounds requires a separate reference estimate.

## The sharp window from an initial expansion

[QuadraticStart.cubic_rate](../FengWangKac/BoltzmannTiltFirstRate.lean) needs the Gaussian and logarithmic derivative estimates only at the initial density $h$. At later times it uses probability densities with a common Gaussian lower bound and the estimate

$$
\|f_t-h-tQ(h,h)\|_1\le Mt^2 .
$$

The upper bound uses [a direct comparison with the retained step](../FengWangKac/BoltzmannTiltFirstOrder.lean). For the lower bound [soft_weak_test](../FengWangKac/BoltzmannPacketSoftTest.lean) identifies the full first variation against a compactly supported smooth function. The proof uses reflected angular averages and an integrable radial majorant for singular relative speeds. [Testing the remainder](../FengWangKac/BoltzmannPacketTaylorProbe.lean) against the shell and ball cutoffs gives the required probability estimates.

For the fixed Schwartz datum, [Example.taylor_window](../FengWangKac/BoltzmannPacketTaylorWindow.lean) consequently proves that for all sufficiently large $N$,

$$
d(\log N)^3/N\le \sup_{0\le t\le N^{-5/6}}H_N(t)\le K(\log N)^3/N
$$

with $d,K>0$. The same reference curve appears on both sides. The Taylor criterion does not require a positive-time weak equation. For a regular solution, [Example.regular_window](../FengWangKac/BoltzmannPacketLogWindow.lean) gives the same two-sided bound directly. It derives the weak tests and initial continuity estimate from the density equation, and uses the regular upper bound above. The next result supplies the Taylor estimate and Gaussian lower bound from weighted classical regularity.

## The classical Schwartz case

[Packets.schwartz_window](../FengWangKac/BoltzmannSchwartzWindow.lean) proves the two-sided window estimate for the same centered positive Schwartz datum, for every allowed kernel with the power-law bounds up to $\pi/2$. [ClassicalFlow.cubic_rate](../FengWangKac/BoltzmannDecayReference.lean) proves the corresponding upper bound for a general initial log slice. These theorems use a nonnegative [classical solution](../FengWangKac/BoltzmannDecayTime.lean) with a pointwise equation on the closed time interval and four spatial derivatives bounded by $L\langle v\rangle^{-24}$. They take local existence in this regularity class as an input. The cited Henderson–Wang existence result and its weighted Sobolev embedding are external.

1. [Translation covariance](../FengWangKac/BoltzmannDecayTranslate.lean) permits differences at fixed relative velocity. [Two mixed differences](../FengWangKac/BoltzmannDecayTranslationGap.lean) of the collision term retain twelve powers of decay. Applying the bilinear estimate to the time increment retains six, enough for the [integrated Taylor remainder](../FengWangKac/BoltzmannDecayTaylor.lean).
2. [Removing the angular and radial cutoffs](../FengWangKac/BoltzmannDecayCancellation.lean) gives a vanishing mass derivative. [Mass conservation](../FengWangKac/BoltzmannDecayMass.lean) follows even before strict positivity is known.
3. [The signed angles](../FengWangKac/BoltzmannDecayFrame.lean) have opposite transverse displacements after changing to the outgoing partner. At a spatial minimum of the density minus a Gaussian $G$, their sum gives $Q(f,f)(v)\ge -C G(v)$ by [the Gaussian tangent inequality](../FengWangKac/BoltzmannDecayContact.lean) and the [angular second moment](../FengWangKac/BoltzmannDecayContactBound.lean).
4. For the barrier $e^{-(C+1)t}G$, a negative minimum over space and time would be attained at positive time. The one-sided time derivative there would have to be nonpositive, contradicting [strict comparison](../FengWangKac/BoltzmannDecayGaussian.lean). This proves the uniform lower envelope needed above.

## The time-integrated gain obstruction

[Example.cost_obstruction](../FengWangKac/BoltzmannPacketTimeCost.lean) proves the first proposition of Section 15 under the same bounded weak density and initial $L^1$ assumptions as the matching lower bound. Write $W_*$ for the full rate restricted to large changes. For every sufficiently large packet radius $R=1000^j$ there is a common $c>0$ such that

$$
S_{3R}(t)\ge cR^6/t \quad(e^{-20R^2}\le t\le e^{-12R^2}),
\qquad \int_{e^{-20R^2}}^{e^{-12R^2}} S_{3R}(t)\,dt\ge 8cR^8 .
$$

The [extended integral](../FengWangKac/BoltzmannPacketInformation.lean) charges zero for zero gain and infinity for positive gain over a zero denominator. It is [invariant under changes on null sets](../FengWangKac/BoltzmannPacketInformationAE.lean). The proof tests the quotient against a constant on the outgoing tube. [Reversal](../FengWangKac/BoltzmannPacketReversal.lean) and the two incoming packets give a [lower bound on its gain mass](../FengWangKac/BoltzmannPacketCloseGain.lean). The [upper bound on its gain marginal](../FengWangKac/BoltzmannPacketZoneGain.lean) uses a measurable zone containing the first projection. The fiber diameter and the ball estimate then [give the factor $R^6/t$](../FengWangKac/BoltzmannPacketTubeCost.lean).

[Packets.schwartz_obstructions](../FengWangKac/BoltzmannPacketSchwartzCost.lean) exhibits one initial density giving both the two-sided cubic entropy order on the shrinking time window and this obstruction for the same weighted classical solution. [Example.regular_cost](../FengWangKac/BoltzmannPacketSchwartzCost.lean) treats the regular logarithmic class. In both cases the gain quotient is [integrable on every bounded energy set](../FengWangKac/BoltzmannPacketCostBound.lean), and the result uses the [ordinary real-valued time integral](../FengWangKac/BoltzmannPacketOrdinaryCost.lean). This rules out an $O(R^6)$ bound on the integrated coefficient in general. A fourth-power logarithmic entropy lower bound at a single time does not follow.

## A static obstruction to the production estimate

[Packets.static_obstruction](../FengWangKac/BoltzmannStaticTheorem.lean) proves the second proposition of Section 15. For the same fixed initial data, let $R=1000^j$ and $N=\lceil\exp(16R^2)\rceil$. The [test density](../FengWangKac/BoltzmannStaticDensity.lean) is proportional to the product law on a fixed energy-per-particle sector, with twice the weight when at least two coordinates enter the remote region. [Each witness](../FengWangKac/BoltzmannStaticWitness.lean) is exchangeable, has total relative entropy at most $\log 4$, and has finite production for every rate under consideration. Along this sequence $N\mathcal J_W\to+\infty$ uniformly over the uncut large-change rate, the cutoffs $0<\varepsilon\le1/2$, and the coordinate used in the marginal term.

The proof uses [a union bound](../FengWangKac/BoltzmannStaticInputs.lean) for all previously marked configurations. A successful [collision from opposite packets](../FengWangKac/BoltzmannStaticHits.lean) contributes $\log 2$. For the marginal correction, $k_W+L$ is [nonnegative with mean $L$](../FengWangKac/BoltzmannStaticProjection.lean) when the frequency is bounded by $L$. A doubled configuration has [at least one other marked coordinate](../FengWangKac/BoltzmannStaticOtherHit.lean), independent of the tagged velocity under the product law. This gives the required one-sided estimate without an exponential moment for $k_W$. After summing over unordered pairs, [the explicit production bound](../FengWangKac/BoltzmannStaticProduction.lean) absorbs both errors [uniformly in the cutoff](../FengWangKac/BoltzmannStaticUniform.lean).

## Integrated production along the actual particle flows

[Packets.Dynamic.dynamic_obstruction](../FengWangKac/BoltzmannDynamicRetained.lean) proves both assertions of the remark in Section 15 for one Schwartz initial density. Write $H$ for the normalized entropy on the conditioned energy branch and $J$ for its large-change production. For all sufficiently large $N$ there is $0<t_N\le N^{-5/6}$ and a maximizing time $s_N\in(0,t_N]$ for $H$ on $[0,t_N]$ such that

$$
\int_0^{s_N}J(r)\,dr >
d(\log N)^3\left(\int_0^{s_N}(H(r)+1/N)\,dr+1/N\right)
$$

with $d>0$ independent of $N$. In the cutoff statement the times $t_N$ are chosen before the angular cutoff. The maximizing time can depend on the cutoff. The proof uses the [maximum argument](../FengWangKac/BoltzmannDynamicMaximum.lean) and the packet lower bound after [conditioning on energy](../FengWangKac/BoltzmannDynamicCutLower.lean).

* [Cutoff dynamics](../FengWangKac/BoltzmannDynamicCutViolation.lean) use a reference with the logarithmic estimates on a positive interval. For each large $N$, the bound holds for all sufficiently small positive cutoffs. The [entropy balance](../FengWangKac/BoltzmannDynamicCutBalance.lean) includes the small-change error and the error from truncating the reference equation.
* [Retained dynamics](../FengWangKac/BoltzmannDynamicRetained.lean) use the same fixed threshold $\tau>0$ in both equations, including $\tau=1$. The [exact balance](../FengWangKac/BoltzmannDynamicExact.lean) gives $\int_0^s J=H(s)-H(0)$. This result applies directly to the globally constructed reference density without a regularity assumption on the evolution.

For the second assertion, [detailed balance](../FengWangKac/BoltzmannLocalDetailedBalance.lean) identifies the density after a binary update. The upper envelope of generation $j$ grows [at most geometrically](../FengWangKac/BoltzmannLocalTree.lean). On a common positive time interval the [Wild expansion](../FengWangKac/BoltzmannLocalExpansion.lean) converges with a Gaussian upper bound, and the zeroth generation gives the Gaussian lower bound. Testing the measure equation on arbitrary measurable sets gives the density equation at each fixed time. Continuity and a countable dense set of times give [one full-measure set of velocities](../FengWangKac/BoltzmannLocalWildSolution.lean) on which it holds at every time. Finally, [invariance of production under changes of representative](../FengWangKac/BoltzmannDynamicRepresentative.lean) transfers the conclusion to the global density.

## Uniform entropic chaos for very soft potentials

[LongTime.uniform_in_time](../FengWangKac/BoltzmannLongTheorem.lean) proves the transfer in Section 16 for $-3<\gamma\le -2$ and the two-sided power law on $(0,\pi/2]$. It gives one family of weak master equation solutions with the finite-time fourth-power bound, the short-time cubic bound, and

$$
\lim_{N\to\infty}\sup_{t\ge 0} H_N(t)=0,\qquad
\lim_{N\to\infty}\sup_{t\ge 0} \|F_{N,k}(t)-f_t^{\otimes k}\|_1=0
\quad\text{for each fixed } k\ge1.
$$

The statement includes finiteness of entropy for every $N\ge2$ and $t\ge0$, relaxation of the reference density and a time-independent Gaussian lower bound. The [marginal statement](../FengWangKac/BoltzmannLongMarginal.lean) uses the first $k$ coordinates. The particle law is exchangeable.

The [direct proof](#direct-relaxation-from-a-fisher-bound) uses a uniform Fisher bound on a regular solution. For comparison, the proof following the manuscript takes the following inputs.

* [Regular](../FengWangKac/BoltzmannLongCompact.lean) requires the integrated equation, positivity, mass one, Gaussian bounds and logarithmic derivative estimates on each compact time interval. The constants can depend on the interval.
* [FisherMonotone](../FengWangKac/BoltzmannLongInformation.lean) requires monotonicity of $\int |\nabla\sqrt{f_t}|^2$ for $t\ge1$. [The classical case](#fisher-information-under-the-angular-hypothesis) now derives it directly.
* [AveragingTheorem](../FengWangKac/BoltzmannLongNormalizedAverage.lean) states the input from [Carlen, Carvalho and Lu, Theorem 1(II)](https://arxiv.org/abs/0808.1064) for normalized three-dimensional solutions with initial moment six. The conclusion is convergence of the time average of the energy-weighted $L^1$ distance. This result is a parameter of the proof. No project axiom asserts it.

### Verifying the one-particle hypotheses

[Conservation](../FengWangKac/BoltzmannLongInvariants.lean) identifies the [equilibrium](../FengWangKac/BoltzmannLongEquilibrium.lean) from the initial mean and strictly positive temperature. Cutting off the angular and relative velocity singularities, reversing the collision, and exhausting the event space give [entropy balance](../FengWangKac/BoltzmannLongBalance.lean). The [weak solution proof](../FengWangKac/BoltzmannLongWeakClass.lean) includes uniform absolute logarithmic integrability, the test identity for functions with bounded Hessian, and the signed pair identity. [Unfolding](../FengWangKac/BoltzmannLongUnfold.lean) preserves the even collision integrals and yields positivity almost everywhere and the two angular moment bounds.

[Centering and rescaling](../FengWangKac/BoltzmannLongNormalize.lean) send the equilibrium to the unit Maxwellian. The change of velocity $v\mapsto w+rv$ multiplies the angular intensity by $r^\gamma$ and leaves time unchanged. The [transformed equation](../FengWangKac/BoltzmannLongCovariance.lean) has the same regularity on each compact interval. [Weighted convergence](../FengWangKac/BoltzmannLongWeighted.lean) therefore gives ordinary averaged convergence in the original coordinates.

### Relaxation and the uniform Gaussian lower bound

A [Sobolev estimate](../FengWangKac/BoltzmannLongSobolev.lean) for compactly supported approximations to $\sqrt{f_t}$ and Fisher monotonicity bound $\int f_t^3$ uniformly after time one. [The entropy comparison](../FengWangKac/BoltzmannLongCubic.lean) uses equal moments and bounds entropy by a constant times the square root of the $L^1$ distance. [Monotonicity](../FengWangKac/BoltzmannLongMonotone.lean) and Pinsker's inequality upgrade convergence along a sequence to [full relaxation](../FengWangKac/BoltzmannLongContinuum.lean).

The [spreading argument](../FengWangKac/BoltzmannSpreadFloor.lean) first obtains a permanent lower bound on the unit ball by retaining collisions whose two outgoing velocities lie in a region of positive density. Successive quadratic barriers then enlarge the ball. The radii are comparable to $2^{j/2}$, the logarithmic loss is bounded by a constant times $2^j$, and the elapsed times have finite sum. The compact-time estimate covers the remaining initial interval.

### Transfer from a fixed time to all later times

For $J_N(t)=N^{-1}D(F_N(t)\mid\mathcal M^{\otimes N})$, [contraction](../FengWangKac/BoltzmannLongContraction.lean) passes from the cut semigroups to the full particle flow. The [fixed-time comparison](../FengWangKac/BoltzmannLongFixed.lean) bounds the error in $J_N(s)-H_N(s)-D(f_s\mid\mathcal M)$ by $K_s\sqrt{H_N(s)}$ when $H_N(s)\le1$. The [uniform comparison](../FengWangKac/BoltzmannLongComparison.lean) uses the Gaussian lower bound to control the change of reference at every $t\ge s$. Taking $N$ large at fixed $s$ and then taking $s$ large completes the estimate. The compact-time rate handles $[0,s]$.

## General data and the positive approximations

[Appendix.Datum](../FengWangKac/BoltzmannAppendixDatum.lean) consists of a positive $C^2$ probability density with a Gaussian upper bound and the pointwise bounds on the first two derivatives of its logarithm. Integrating the logarithmic gradient gives the lower bound $f(0)e^{-L}e^{-(L+1)|v|^2}$. The upper and lower exponents may be far apart.

For $0<\sigma\le1$, the [normalized added tail](../FengWangKac/BoltzmannAppendixTail.lean) is proportional to $e^{-\sigma |v|^2}\langle v\rangle^{-8}$. The [score and Hessian estimates](../FengWangKac/BoltzmannAppendixSlope.lean) are uniform in $\sigma$. The [mixture proof](../FengWangKac/BoltzmannAppendixMixture.lean) first estimates the derivatives relative to the density, which are stable under positive linear combinations. The [initial approximation](../FengWangKac/BoltzmannAppendixApproximation.lean) has $L^1$ error at most $2\delta$ and uniform error at most $\delta(C+\mathrm{tailScale}(1))$. When $\sigma$ stays below the original upper exponent by a fixed positive amount, the [initial Gaussian quotient](../FengWangKac/BoltzmannAppendixInitialBudget.lean) has bounded supremum and mass independently of both small parameters.

## Comparison and passage to the limit

[Appendix.regular_unique](../FengWangKac/BoltzmannAppendixRegularPath.lean) gives pointwise uniqueness in the logarithmically controlled class for every folded angular kernel and $-3<\gamma\le-2$. [Classical.compare](../FengWangKac/BoltzmannAppendixClassical.lean) also applies to a nonnegative solution with an $L^1$ trace at zero and continuous time dependence for positive times. On each strip $[\tau,T]$ only two spatial derivatives with weight $\langle v\rangle^8$ are required. Their bounds may diverge as $\tau$ decreases to zero. The second solution has estimates down to time zero.

* [Weighted differences](../FengWangKac/BoltzmannAppendixSecond.lean) follow from the local Lipschitz bound on the log derivative. [Collision reversal](../FengWangKac/BoltzmannAppendixDissipative.lean) gives dissipativity in the first argument for any measurable sign test, including a choice at zero.
* The [mixed estimate](../FengWangKac/BoltzmannAppendixMixed.lean) bounds $\|Q(g,h)\|_1$ by $K_g\|h\|_1$. For a nonnegative second factor the gain transformation retains a [one-sided bound with the speed cutoff](../FengWangKac/BoltzmannAppendixGain.lean). Opposite displacements control the negative part by a second difference. [Reversing the order of integration](../FengWangKac/BoltzmannAppendixTranspose.lean) puts the weight on the regular factor. Conservation gives the absolute integral, and splitting the second factor in the tested equation allows signed data. The constant is independent of the cutoff.
* The [integrated sign rule](../FengWangKac/BoltzmannAppendixAbsolute.lean) handles zeros of the difference by smooth approximation. Fubini and Grönwall give $\|u_t-q_t\|_1\le e^{K_q(t-s)}\|u_s-q_s\|_1$. Taking $s\downarrow0$ gives [comparison from an initial trace](../FengWangKac/BoltzmannAppendixTrace.lean).

[Appendix.Scheme](../FengWangKac/BoltzmannAppendixStopping.lean) specifies stopped approximations, including common spatial estimates, convergence of the initial values, domination and convergence of the rates, and contact at a premature stopping time. [Extraction](../FengWangKac/BoltzmannAppendixExtract.lean) gives a limit for the stopping times and the constantly extended densities. The [quadratic remainder](../FengWangKac/BoltzmannAppendixLogLimit.lean) identifies every subsequential limit of the log derivatives. The [uniform estimates](../FengWangKac/BoltzmannAppendixStrong.lean) give convergence of densities and their spatial derivatives uniformly in velocity on bounded time intervals, and uniform convergence in $L^1$. [Dominated convergence with varying upper endpoints](../FengWangKac/BoltzmannAppendixTimeLimit.lean) proves the integrated equation through the limiting time.

[Scheme.conservative and Scheme.continuation](../FengWangKac/BoltzmannAppendixCompletion.lean) give a positive lifetime, preservation of mass, momentum and energy, and removal of the stopping condition in the presence of a bounded classical solution. These statements take the sequence in `Scheme` as input. The construction at fixed angular cutoff is given below. The uniform bounds for passage to the limit require additional estimates.

## Finite angular regularization for general data

[Appendix.Regularized.orbit_until](../FengWangKac/BoltzmannAppendixOrbitExistence.lean) takes the positive mixture from Appendix A, $-3<\gamma\le-2$, an angular cutoff, a time horizon $T>0$ and a cap $K$ on the initial Gaussian quotient. There is no cutoff in relative speed. It constructs a solution on $[0,\tau]$ with $0<\tau\le T$. If $\tau<T$, some velocity satisfies $f_\tau(v)e^{\sigma |v|^2}>K$. The cap can be chosen independently of the small parameters when the gap to the original Gaussian exponent is fixed.

* [The collision estimate](../FengWangKac/BoltzmannAppendixJetCollision.lean) uses the weight $\min(1,R\langle v\rangle^{-8})$ and an independent factor $L^j$ on derivatives of order $j\le2$. Conservation of energy lets either outgoing velocity carry the polynomial weight. Neither $R$ nor $L$ appears in the bilinear constant.
* [Time Taylor coefficients](../FengWangKac/BoltzmannAppendixCoefficients.lean) obey a geometric bound. [Absolute summability](../FengWangKac/BoltzmannAppendixCauchy.lean) allows integration and regrouping by total degree. The [resulting series](../FengWangKac/BoltzmannAppendixAnalyticFlow.lean) solves the equation. [Mixed derivatives](../FengWangKac/BoltzmannAppendixMixedSeries.lean) commute with the time derivative through second order in velocity. The [continuation proof](../FengWangKac/BoltzmannAppendixContinue.lean) enlarges the two auxiliary bounds at each restart and uses a common positive lifespan.
* A [signed minimum principle](../FengWangKac/BoltzmannAppendixPositive.lean) gives nonnegativity. [The gain and loss estimate](../FengWangKac/BoltzmannAppendixFloor.lean) then propagates a positive multiple of $\langle v\rangle^{-8}$ for the quotient. This suffices for control at infinity without assuming a limit of the rescaled derivatives. [The initial bounds](../FengWangKac/BoltzmannAppendixGuardDatum.lean) include the conversion between the normalized Maxwellian used by the collision operator and the unnormalized Gaussian of Appendix A.
* [Conservation](../FengWangKac/BoltzmannAppendixInvariant.lean) holds for every collision invariant integrable against the Maxwellian, in particular mass, momentum and kinetic energy. The [physical density](../FengWangKac/BoltzmannAppendixOrbit.lean) is positive and satisfies the equation and its first two spatial derivatives, with one-sided time derivatives at both endpoints.

For the specified angular tilt, [the tail estimates](../FengWangKac/BoltzmannAppendixTailSquare.lean) are uniform in the grazing parameter and the upper integration endpoint. The constants in the local construction and its positive polynomial lower bound may still depend on the cutoff. The compactness argument above requires uniform Gaussian and logarithmic derivative bounds up to the stopping time.

## Uniform Gaussian bounds in Appendix A

[Regularized.gaussian_windows](../FengWangKac/BoltzmannAppendixUniformGaussian.lean) proves the Gaussian lemma for general data. Given $T>0$ and a physical density bound $B$ larger than the initial Gaussian amplitude, it selects a common $\sigma>0$, as small as prescribed, and a range $0<\delta\le\delta_0$. Every folded angular cutoff dominated by the reference angular measure admits a positive conservative solution with

$$
c_T e^{-(L+1)|v|^2}\le f_t(v)\le K_T e^{-\sigma |v|^2},\qquad
\int f_t(v)e^{\sigma |v|^2}\,dv\le K_T .
$$

The constants are independent of the angular cutoff and the mixture parameter. If the interval ends before $T$, the density attains $B$ at a finite velocity. The speed kernel remains $|v-w|^\gamma$ throughout.

* [Fixed-cutoff regularity](../FengWangKac/BoltzmannAppendixRoughLog.lean) separates the quadratic Gaussian part of $\log f$. The resulting bounds justify [the angular representation](../FengWangKac/BoltzmannAppendixRoughDatum.lean). A negative minimum of the difference from a Gaussian gives the [uniform lower estimate](../FengWangKac/BoltzmannAppendixGaussianLower.lean).
* At a maximum of $h=f e^{\sigma |v|^2}$, [transverse transport](../FengWangKac/BoltzmannAppendixGaussianTaylor.lean) moves the Gaussian ratio onto the partner. Symmetric displacements and the bound $6\sigma$ on the Gaussian Hessian control [the drift at the maximum](../FengWangKac/BoltzmannAppendixUpperContact.lean).
* [Collision reversal](../FengWangKac/BoltzmannAppendixWeightReversal.lean) justifies the unbounded exponential test by first proving integrability of the incoming pair of quotients. [Cancellation of the transverse first variation](../FengWangKac/BoltzmannAppendixWeightKick.lean) bounds the [mass derivative](../FengWangKac/BoltzmannAppendixWeightMass.lean) by a coefficient containing $2\sqrt{\sigma}+6\sigma$.
* [Simultaneous comparison](../FengWangKac/BoltzmannAppendixBootstrap.lean) uses a fixed exponential ceiling for both the maximum and the mass. The proof [chooses the exponent](../FengWangKac/BoltzmannAppendixCeiling.lean) after fixing the ceiling, then excludes a first crossing. [Stopping at the physical cap](../FengWangKac/BoltzmannAppendixPhysicalStop.lean) eliminates the earlier possible obstruction from the quotient.

The following comparisons supply the uniform logarithmic derivative estimates for compactness.

## Appendices B and C. Directional contacts and far angles

The comparison uses the operator norm of the bilinear form $D^2 f/f$. Testing on two independent unit directions gives the required derivative bounds and preserves the constant one in the compression estimate.

* [The weight](../FengWangKac/BoltzmannAppendixHeight.lean) uses $U=1+s+\log C$ and satisfies $S\ge 1+s\langle v\rangle^2$. [The exterior estimate](../FengWangKac/BoltzmannAppendixJetExterior.lean) places both normalized quantities below $4s+\epsilon$ outside a ball whose radius may depend on the cutoff. [Joint continuity](../FengWangKac/BoltzmannAppendixSpatialJets.lean) and [directional time derivatives](../FengWangKac/BoltzmannAppendixJetTime.lean) hold through the endpoints of each stopped interval.
* [Scalar supporting tests](../FengWangKac/BoltzmannAppendixJetBarrier.lean) suffice at a first contact, even with multiple norm-maximizing directions. The [first comparison](../FengWangKac/BoltzmannAppendixSlopeContact.lean) uses no uniform Hessian bound. The [second comparison](../FengWangKac/BoltzmannAppendixBendContact.lean) may use the resulting gradient bound. The two comparison principles used in [the uniform windows](../FengWangKac/BoltzmannAppendixContactReduction.lean) are `SlopePrinciple` and `BendPrinciple`.
* [Contractive compression](../FengWangKac/BoltzmannAppendixCompression.lean) gives a [common saving](../FengWangKac/BoltzmannAppendixJetGain.lean) in both principal gain brackets. [Exponentiation](../FengWangKac/BoltzmannAppendixPrincipalBudget.lean) turns it into a fourth-order partner tail. [A two-center convolution estimate](../FengWangKac/BoltzmannAppendixConvolution.lean) gives the required $\langle v\rangle^{-2}$ decay directly, including $\gamma=-2$.
* [The directional integrands](../FengWangKac/BoltzmannAppendixContactForms.lean) include the radial first and second derivatives and the variation of the transported frame. Above the [relative-speed threshold](../FengWangKac/BoltzmannAppendixSeparateForms.lean) their lower-order errors have bounds independent of the contact level. At smaller speeds, [quadratic cancellation](../FengWangKac/BoltzmannAppendixRatioTaylor.lean) removes the inverse square. [Both full far-angle integrands](../FengWangKac/BoltzmannAppendixFarForms.lean) are bounded above by a constant times $\theta^2\langle v\rangle^4\langle w\rangle^{-4}$ for $\theta>\zeta/\langle v\rangle^2$.
* [Haar invariance](../FengWangKac/BoltzmannAppendixFrameDerivative.lean) gives the angular divergence identity. [Boundary fluxes](../FengWangKac/BoltzmannAppendixFluxBoundary.lean) vanish by linear cancellation at the origin and decay at infinity. [Integration by parts](../FengWangKac/BoltzmannAppendixSpinParts.lean) transfers differentiation to the moving frame for fields satisfying these conditions.

## Appendices B and C. Transport and angular integration

The integration by parts now applies to both collision tests. The small-angle inequalities concern two paired functions of one angle, one for each order of differentiation.

* The [two transfer identities](../FengWangKac/BoltzmannAppendixRayTransfer.lean) apply to a twice differentiable field of the observation point and two orthogonal spokes. [Product estimates](../FengWangKac/BoltzmannAppendixProductDecay.lean) verify the decay, diagonal vanishing and first-order cancellation for the actual collision difference. [The moving derivatives](../FengWangKac/BoltzmannAppendixScatteringMotion.lean) include the mixed derivative of the frame.
* [Differentiation under the integral](../FengWangKac/BoltzmannAppendixAngleDerivative.lean) uses an integrable bound on a full neighborhood of each velocity. [The two directional tests](../FengWangKac/BoltzmannAppendixContactIntegral.lean) follow for every folded cutoff. [Integration over the far angles](../FengWangKac/BoltzmannAppendixIntegratedFar.lean) leaves only the interval up to $r=\zeta/\langle v\rangle^2$.
* For the gradient, the [half-angle change of variables](../FengWangKac/BoltzmannAppendixHalfShift.lean) precedes the transfer. It separates a multiple of the unshifted product from a difference which vanishes at zero speed. Thus the [singular term](../FengWangKac/BoltzmannAppendixShiftedTest.lean) involves $p_\theta-1$ directly. The loss correction uses ordinary translation of both velocities.
* For every $\varepsilon>0$ and $r\le 1$, the [angular tail multiplier](../FengWangKac/BoltzmannAppendixMultiplierEnergy.lean) has bounded square integral, uniformly in both parameters. The comparison uses the smaller of $\varepsilon$ and $1$ only in the dominating power. [Angular integration](../FengWangKac/BoltzmannAppendixAngularAbsorption.lean) can then exchange a path integral for a local term and a quadratic remainder.
* [Transverse reflection and convolution](../FengWangKac/BoltzmannAppendixReflectedBudget.lean) turn the paired angular bound into a bound of order $\langle v\rangle^2$. [Joint absolute integrability](../FengWangKac/BoltzmannAppendixJointGrazing.lean) justifies the exchange of the frame and angular integrals. The theorems `slope_reduction` and `bend_reduction` use the paired inequalities proved below.

## Appendices B and C. The two contact inequalities

The small-angle proof uses the half-angle identity for both derivatives. Write $d=\tan(\theta/2)r\omega$, $p=f(v+d)/f(v)$ and $\ell(p)=p\log p-p+1$. The partner density in the shifted integral is evaluated at $w$.

* At a gradient contact the [norm deficit](../FengWangKac/BoltzmannAppendixDualGap.lean) gives a term $-p\lVert Z\rVert^2$ with $Z=(G(v+d)-G(v))/\sqrt K$. The [radial error estimate](../FengWangKac/BoltzmannAppendixRadialPayment.lean) subtracts $G(v)\cdot d$ before applying the fundamental theorem of calculus. This linear term integrates to zero by reflection. [Angular integration](../FengWangKac/BoltzmannAppendixShiftAbsorption.lean) absorbs the path integral using $\ell(p)$ and $p\lVert Z\rVert^2$. The [gradient comparison](../FengWangKac/BoltzmannAppendixSlopePrinciple.lean) is independent of any uniform Hessian bound.
* For the second derivative a single displacement generally has a nonzero first variation at zero speed. [Adding the opposite displacements](../FengWangKac/BoltzmannAppendixBalancedField.lean) before the second integration by parts restores first-order cancellation. The [averaged transfer](../FengWangKac/BoltzmannAppendixBalancedAverage.lean) and [reflection identity](../FengWangKac/BoltzmannAppendixLiftReflection.lean) give a paired test with the odd terms removed.
* For a supporting pair $\xi,\eta$, put $q(z)=S(z)-T_f(z)(\xi,\eta)/K$. The [bilinear deficit](../FengWangKac/BoltzmannAppendixBilinearGap.lean) controls transverse components of both rows by $\sqrt{2S(z)q(z)}$. [Transport of the supporting directions](../FengWangKac/BoltzmannAppendixLiftPrincipal.lean) preserves a negative contribution $-p q(v+d)/2$. The gradient bound supplies [Gaussian domination](../FengWangKac/BoltzmannAppendixLiftEnvelope.lean) along the path.
* The [derivative of the shifted score](../FengWangKac/BoltzmannAppendixScorePrimitive.lean) is $p T_f(v+d)(d',\cdot)$. The [paired Taylor bounds](../FengWangKac/BoltzmannAppendixLiftTaylor.lean) control the inverse powers of $r$. The [path estimates](../FengWangKac/BoltzmannAppendixLiftPayment.lean) and [absorption](../FengWangKac/BoltzmannAppendixLiftAbsorption.lean) finish the [second contact inequality](../FengWangKac/BoltzmannAppendixBendPrinciple.lean). Both principles hold uniformly in the angular regularization.

## The very soft theorem and the constructed example

For $-3<\gamma\le-2$ and a folded angular marginal comparable to $\theta^{-1-\nu}$ on $(0,\pi/2]$, $0<\nu<2$, [very_soft_potentials](../FengWangKac/BoltzmannVerySoftTheorem.lean) starts with a strictly positive $C^2$ probability density satisfying the upper Gaussian and two logarithmic derivative bounds. The [uniform stopped solutions](../FengWangKac/BoltzmannAppendixWindows.lean) follow from the data. [Passage to the limit](../FengWangKac/BoltzmannAppendixExistence.lean) gives a local interval of positive length, a time-integrated solution, conservation of momentum and energy, and uniqueness in the indicated interior class. The logarithmic gradient is locally Lipschitz. On a prescribed interval, **very_soft_classical** obtains the estimates from a bounded classical solution with the stated positive-time regularity and initial trace.

[LogSolution.all_rates](../FengWangKac/BoltzmannVerySoftRates.lean) uses one particle solution for all the estimates. Its normalized entropy is bounded by $K(1+\log N)^4/N$ on $[0,T]$ and by $K(1+\log N)^3/N$ up to $\min(T,N^{-5/6})$. When $A<2a$ holds in the Gaussian estimates on the interval, the full-interval bound improves to $K/N$. Each bound includes the marginal estimates.

[Packets.sharp_local_example](../FengWangKac/BoltzmannPacketSharpLocal.lean) fixes the centered Schwartz datum of energy three before choosing the kernel. For every kernel in this class it constructs the local solution and proves the [peak estimate](../FengWangKac/BoltzmannPacketConstructed.lean), the matching upper and lower bounds on the shrinking interval, and the obstruction for the ordinary time-integrated large-change gain. No separate existence theorem or initial $L^1$ increment estimate is needed for this example. The lower bound concerns a sequence of times tending to zero.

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
