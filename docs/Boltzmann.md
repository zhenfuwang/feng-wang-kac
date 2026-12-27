# From Kac's particle system to the Boltzmann equation by relative entropy

This guide follows the Boltzmann manuscript by Xuanrui Feng and Zhenfu Wang. Theorems here live in the namespace `FengWangKac.Boltzmann`. The particle generator divides by $N-1$. The surface measure has mass $4\pi$. A rate includes the angular density against this surface measure.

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

These time-dependent results concern an invariant region with an initial density bounded above and away from zero there. Passage to the entire velocity space and quantitative bounds on the production require further estimates.
