# Very soft potentials beyond the critical line

This guide supplements the [Boltzmann proof index](Boltzmann.md). The declarations below are in `FengWangKac.Boltzmann`. The starting point is the [initial datum](../FengWangKac/BoltzmannAppendixDatum.lean) with constants $C,a,L$, the folded angular power law of order $0<\nu<2$, the Fisher inequality on the sphere for the unfolded kernel and $\gamma^2\le 4\Lambda$. We use $-3<\gamma\le-2$ and write $\sigma=-2-\gamma-\nu$.

[Terminal.alternative](../FengWangKac/BoltzmannTerminalAlternative.lean) gives the main statement for $\sigma\ge0$. From the data alone it constructs a global conservative dissipative solution with Fisher control, proves relaxation to equilibrium and constructs a single family of particle laws. Either the classical conclusions hold globally, or the initial classical branch has a finite lifespan $T_*$ and entropic chaos holds uniformly on **the closed interval $[0,T_*]$**. The proof does not establish that the second case occurs.

## Where classical existence holds globally

* [ISV.through_critical](../FengWangKac/BoltzmannCriticalCorollary.lean) covers $\sigma\le0$. At equality the [critical argument](Boltzmann.md#global-construction-on-the-critical-line) uses integrated dissipation of the sum of the two scores.
* [ISV.uniform_crossing](../FengWangKac/BoltzmannHSUkCorollary.lean) gives a number $\delta>0$, common to the prescribed angular law and data class $C,a,L$. For every admissible exponent with $\sigma\le\delta$ the theorem gives global classical existence, the finite-time estimates, relaxation, a uniform Gaussian floor and time-uniform entropic chaos. The width is independent of the time horizon. The proof supplies no numerical value for it.
* [ISV.near_equilibrium](../FengWangKac/BoltzmannHSLlCorollary.lean) covers every compact kinetic interval $[\gamma_0,-2]$ with $\gamma_0>-3$ if $H(f_0\mid M_{\Theta,w})$ is sufficiently small. The threshold and the global density bound are uniform in the mean $w$, the exponent in that interval and the initial datum with fixed $C,a,L$. They can depend on the interval, the kernel and the prescribed temperature $\Theta>0$.

[Finite-time stability](../FengWangKac/BoltzmannStabilityNeighborhood.lean) controls simultaneous changes in the datum and the kinetic exponent. The passage to all times combines [uniform moment estimates](../FengWangKac/BoltzmannHSLkUniform.lean), [damping at a large maximum](../FengWangKac/BoltzmannDampingCollision.lean), [control of the loss integral](../FengWangKac/BoltzmannDampingLoss.lean) and [late-time stability](../FengWangKac/BoltzmannHSUjTheorem.lean). A regular solution is [jointly smooth](../FengWangKac/BoltzmannHSUgGlobal.lean) for positive times and [smooth as a curve in Schwartz space](../FengWangKac/BoltzmannHSUgStrong.lean) on the open half-line.

## Global weak evolution

The [approximation scheme](../FengWangKac/BoltzmannHSLmScheme.lean) adds a vanishing angular component of higher order. Moving $\gamma$ slightly toward zero keeps the spherical inequality available even at equality. Compactness gives a subsequence converging in $L^1$ at each time. The construction makes no uniqueness assertion for arbitrary weak solutions.

The [weak formulation](../FengWangKac/BoltzmannHSLmGlobal.lean) includes conservation of mass, momentum and energy, Lipschitz continuity in $L^1$ in time, a uniform cubic integral and uniform bounds on every polynomial moment. The [entropy inequality](../FengWangKac/BoltzmannHSLnGlobal.lean) applies on every subinterval. [Relaxation](../FengWangKac/BoltzmannHSLnLate.lean) holds in relative entropy and in $L^1$.

The [Fisher solution](../FengWangKac/BoltzmannHSLqGlobal.lean) has a Gaussian lower bound on each finite interval. At each time the [weak derivative identities](../FengWangKac/BoltzmannHSLqSob.lean) give $G_t=2\nabla\sqrt{f_t}$ and $\nabla f_t=\sqrt{f_t}G_t$. With the [center dissipation](../FengWangKac/BoltzmannHSLqCenter.lean) denoted by $D_c$, the bound is

$$
  2\int |G_t|^2\,dv + \int_0^t D_c(f_s,G_s)\,ds
  \le 2 I(f_0).
$$

In particular the center dissipation is integrable on the full half-line. The [identification theorem](../FengWangKac/BoltzmannHSLpIdentification.lean) gives agreement almost everywhere in velocity at every time in the lifespan of a regular solution with the same datum.

## The exceptional set

Suppose $0<\sigma<\nu$, or equivalently $\gamma+\nu<-2<\gamma+2\nu$. For the solution constructed by [global_regular_parts](../FengWangKac/BoltzmannHSUrRegularity.lean), the times of failure of local essential boundedness form a compact null set $E\subset(0,\infty)$ with

$$
  \dim_{\rm H} E \le \frac{\sigma}{\nu}.
$$

On the complement at positive times the solution is jointly smooth and satisfies the equation pointwise. The construction uses [interior estimates of every order](../FengWangKac/BoltzmannHSEwInterior.lean) and gives convergence of the approximating solutions and collision operators in weighted spatial seminorms on compact regular time sets. The [first singular time](../FengWangKac/BoltzmannHSUpInterval.lean), if it exists, is independent of the chosen approximation.

The [time integral estimate](../FengWangKac/BoltzmannHSUsLimit.lean) controls $\int_0^T\|f_t\|_\infty^p\,dt$ for every $0<p<(\nu-\sigma)/(1-\sigma)$. The [continuation criterion](../FengWangKac/BoltzmannHSLpCriterion.lean) for general viscosity limits requires $p=-2-\gamma=\nu+\sigma$ on each finite interval. The former range falls short of this exponent. A finite lifespan would force [a lower bound on the peak](../FengWangKac/BoltzmannHSUpBlowup.lean) of order $(T_*-t)^{-1/(-2-\gamma)}$. In the intermediate range it also forces the [one-sided Fisher information bound](../FengWangKac/BoltzmannHSUpTrace.lean)

$$
  \lim_{r\downarrow0}\frac{I(f_{T_*-r})-I(f_{T_*-})}{r^\alpha}
  =+\infty \qquad \text{for every }\alpha>\sigma/\nu.
$$

Here $I(f_{T_*-})$ denotes the left limit of the information along the classical branch.

## Entropic chaos at the endpoint

Write $H_N(F\mid g)=N^{-1}H(F\mid g^{\otimes N})$. The proof of [through_first_loss](../FengWangKac/BoltzmannTerminalEndpoint.lean) works even when $\sigma\ge\nu$. No regularity of the one-particle solution at the terminal time is assumed.

1. Fix a density $g$ whose ratio to a centered Maxwellian is bounded below by a positive constant and bounded in $C_b^2$. Reversibility controls the growth of relative entropy by the square of the change in $\log(g\otimes g)$. After the angular integral, the [bound for a single pair](../FengWangKac/BoltzmannTerminalSquare.lean) uses $r^{\gamma+4}$ at relative speed $r\le1$ and $r^{\gamma+2}$ at $r\ge1$. These bounds give a [cutoff-independent estimate](../FengWangKac/BoltzmannTerminalParticles.lean) for the original particle law,
   $H_N(F_N(t)\mid g)\le H_N(F_N(s)\mid g)+C_g(t-s)$.
2. At $T_*$ choose the [smooth comparison density](../FengWangKac/BoltzmannTerminalSlice.lean) so that
   $2H(f_{T_*}\mid g)+\log\int g^2/f_{T_*}$ is arbitrarily small. The expression is [invariant under scaling](../FengWangKac/BoltzmannTerminalCharge.lean) of $g$ if the two terms are written as integrals before normalization. The construction first clips the ratio to a Gaussian and then uses smooth approximating solutions.
3. The [order-two change of reference](../FengWangKac/BoltzmannTerminalSwitch.lean) bounds $H_N(F_N(t)\mid f_t)$ by $2H_N(F_N(t)\mid g)+\log\int g^2/f_t$. The Gaussian floor bounds the variation of the last integral by a constant times $\|f_t-f_{T_*}\|_1$. [Entropy convergence](../FengWangKac/BoltzmannTerminalTrace.lean) allows one to choose a fixed regular time $s<T_*$ sufficiently close to the endpoint. The constants depending on $g$ are fixed before choosing $s$.
4. For this fixed $s$, [the estimates on the classical interval](../FengWangKac/BoltzmannTerminalBefore.lean) give $H_N(F_N(s)\mid g)\to H(f_s\mid g)$. Splitting at $s$ proves
   $\lim_{N\to\infty}\sup_{0\le t\le T_*}H_N(F_N(t)\mid f_t)=0$.
   The [marginal limits](../FengWangKac/BoltzmannTerminalLimits.lean) hold uniformly on the same closed interval for each fixed particle count.

This last limit is qualitative at $T_*$. The logarithmic rates are proved on each shorter closed interval. Ruling out finite loss of regularity for general data in the remaining range, and thereby extending those rates and uniform chaos to all times, remains open in this formalization.
