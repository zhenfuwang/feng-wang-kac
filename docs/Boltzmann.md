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
