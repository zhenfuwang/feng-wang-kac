# Finite-time entropy at inverse particle number scale

## Statement

[Sharp.inverse_from_initial](../FengWangKac/SharpInverseFromInitial.lean) starts from Assumption 1.2 and constructs both solutions. The same particle family and Landau flow also satisfy the [local rates](../FengWangKac/SharpLocalFromInitial.lean).

[SharpInverseParticle.lean](../FengWangKac/SharpInverseParticle.lean) proves `FengWangKac.Sharp.inverse_particle_rate`. For each choice of the five data bounds of the original paper there exist positive $A,C$ such that, for every $N\ge 1$ and $T\ge 0$,

$$
\sup_{0\le t\le T} H_N(t) \le \frac{A e^{CT}}{N},
\qquad H_N(t)=\frac1N D(F_N(t)\mid f_t^{\otimes N}).
$$

The solution class is the one in [OriginalPaper.lean](../FengWangKac/OriginalPaper.lean). The particle solution is arbitrary within the weak class and its product initial condition holds almost everywhere. The conclusion includes finite entropy on the whole interval. The direct marginal consequences are $D(F_{N,k}\mid f_t^{\otimes k})\le k A e^{CT}/N$ and an $L^1$ estimate of order $\sqrt{k/N}$. The optimal local estimate requires separate arguments.

## Why the cutoff no longer costs a logarithm

[SharpDefect.lean](../FengWangKac/SharpDefect.lean) gives, for each $\varepsilon>0$, a constant independent of the particle count such that

$$
\int \mathcal V_N F \le \varepsilon D_N + C_\varepsilon(H_N+1/N).
$$

Here $D_N$ is the normalized relative dissipation. This is a spatial estimate for a Gaussian profile with two continuous derivatives and the stated logarithmic derivative bounds. The law has finite relative entropy, almost-everywhere support on the energy sublevel and a weak relative score of finite dissipation. The integrand on the left is proved integrable. See the [original proof guide](ProofGuide.md) for the domain issue in Proposition 3.5.

The following proof replaces the cutoff-dependent part of the original argument.

1. [Coercivity](../FengWangKac/SharpCoercivity.lean) retains the tangential square. At velocity $v$, write $x=\langle v\rangle$. The metric on the projected score $p$ is $x^{-3}(|p|^2+|v\times p|^2)$. The [dual bound](../FengWangKac/SharpDual.lean) uses $x(|z|^2+|v\cdot z|^2)$ for a flux $z$.
2. [Select labels by energy](../FengWangKac/SharpCrowded.lean). Write $T(r)$ for the total bracket energy above scale $r$. Mark label $i$ when $x_i T(x_i/2)>D N$. Rounding the smallest marked scale down to an integer reduces the product exponential moment to a geometric sum. The [entropy inequality](../FengWangKac/SharpCrowdedEntropy.lean) then bounds the expected total energy of the marked labels by a constant times $N H_N+1$.
3. [Remove pairs](../FengWangKac/SharpRemoved.lean) only when both endpoints are marked. Symmetry and tangency preserve the affine part of the projection. The removed terms cost a fraction of the collision form and the energy from step 2. On a marked row the smallest unmarked partner controls the [remaining tail](../FengWangKac/SharpRetained.lean).
4. [Estimate the radial component](../FengWangKac/SharpRadialFixed.lean) on the unmarked rows using a local exponential moment and the deterministic cap supplied by the selection rule. [Weighted averaging](../FengWangKac/SharpWeightedAverage.lean) and the energy sublevel give an entropy bound uniform in the truncation radius. The [projection estimate](../FengWangKac/SharpProjectedCost.lean) combines these costs with the vector estimate.
5. [Integrate against the weak score](../FengWangKac/SharpIntegrated.lean) and add the affine term. The [IMS partition](../FengWangKac/SharpIMS.lean) introduces an entropy error at most $\log(2)/N$ and a dissipation error of order $N^{-2}$. For the [large-velocity part](../FengWangKac/SharpStatic.lean) choose $R\ge 1$ with $cR^2\ge N$. Its exponential error is then at most $1/N$.

## From the spatial estimate to the dynamics

[SharpWeakEntropy.lean](../FengWangKac/SharpWeakEntropy.lean) applies the estimate with $\varepsilon=1$ at almost every positive time on the low-energy branch. The entropy inequality on intervals cancels the entire dissipation. [SharpEntropyComparison.lean](../FengWangKac/SharpEntropyComparison.lean) applies integral Grönwall to the low-energy entropy shifted by $1/N$. The original exponentially small high-energy cost transfers the result to the full law. Uniqueness transfers it to every weak solution with the same initial density.
