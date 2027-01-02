# Very soft potentials beyond the critical line

This guide supplements the [Boltzmann proof index](Boltzmann.md). The declarations below are in `FengWangKac.Boltzmann`. The starting point is the [initial datum](../FengWangKac/BoltzmannAppendixDatum.lean) with constants $C,a,L$, the folded angular power law of order $0<\nu<2$, the Fisher inequality on the sphere for the unfolded kernel and $\gamma^2\le 4\Lambda$. We use $-3<\gamma\le-2$ and write $\sigma=-2-\gamma-\nu$.

[Terminal.alternative](../FengWangKac/BoltzmannTerminalAlternative.lean) gives the main statement for $\sigma\ge0$. From the data alone it constructs a global conservative dissipative solution with Fisher control, proves relaxation to equilibrium and constructs a single family of particle laws. Either the classical conclusions hold globally, or the initial classical branch has a finite lifespan $T_*$ and entropic chaos holds uniformly on **the closed interval $[0,T_*]$**. The proof does not establish that the second case occurs.

## What a first loss of regularity would require

For $\gamma+\nu<-2$, [FixedBall.from_datum](../FengWangKac/BoltzmannFixedBallAlternative.lean)
starts with the datum, power law and sphere assumptions above. It constructs a
single global Fisher solution $u$ relaxing to equilibrium and the physical
particle family $Z$. The theorem has the following alternatives.

1. There is a global classical solution $q$ with the
   [continuation conclusions](../FengWangKac/BoltzmannContinuationRates.lean),
   including time-uniform entropic chaos. For each $t\ge0$, the densities
   $u_t$ and $q_t$ agree almost everywhere.
2. The first classical lifespan $T$ is finite. The family $Z$ is
   entropically chaotic uniformly through $T$, including the endpoint.
   Every left neighborhood of $T$ has unbounded critical ball quotients.
   At every sufficiently large normalized level there is both a
   [moving-center interval](#critical-occupation-on-geometric-radii) and a
   [fixed-center interval](#holding-the-center-fixed-in-time) of excess.
   All tests in [FixedBall.Endpoint](../FengWangKac/BoltzmannFixedBallMovingGlobal.lean)
   fail at this same $T$.

The proof uses the viscosity scheme and its subsequential limit, both
constructed from the initial assumptions. The second branch is a necessary
description of a hypothetical singularity. Its impossibility for arbitrary
data is open. In particular, the critical ball estimate on a left
neighborhood concerns the evolving solution. An initial estimate with
the same exponent alone does not supply that hypothesis in these proofs.

## Where classical existence holds globally

* [ISV.through_critical](../FengWangKac/BoltzmannCriticalCorollary.lean) covers $\sigma\le0$. At equality the [critical argument](Boltzmann.md#global-construction-on-the-critical-line) uses integrated dissipation of the sum of the two scores.
* [ISV.uniform_crossing](../FengWangKac/BoltzmannHSUkCorollary.lean) gives a number $\delta>0$, common to the prescribed angular law and data class $C,a,L$. For every admissible exponent with $\sigma\le\delta$ the theorem gives global classical existence, the finite-time estimates, relaxation, a uniform Gaussian floor and time-uniform entropic chaos. The width is independent of the time horizon. The proof supplies no numerical value for it.
* [ISV.near_equilibrium](../FengWangKac/BoltzmannHSLlCorollary.lean) covers every compact kinetic interval $[\gamma_0,-2]$ with $\gamma_0>-3$ if $H(f_0\mid M_{\Theta,w})$ is sufficiently small. The threshold and the global density bound are uniform in the mean $w$, the exponent in that interval and the initial datum with fixed $C,a,L$. They can depend on the interval, the kernel and the prescribed temperature $\Theta>0$.

[Finite-time stability](../FengWangKac/BoltzmannStabilityNeighborhood.lean) controls simultaneous changes in the datum and the kinetic exponent. The passage to all times combines [uniform moment estimates](../FengWangKac/BoltzmannHSLkUniform.lean), [damping at a large maximum](../FengWangKac/BoltzmannDampingCollision.lean), [control of the loss integral](../FengWangKac/BoltzmannDampingLoss.lean) and [late-time stability](../FengWangKac/BoltzmannHSUjTheorem.lean). A regular solution is [jointly smooth](../FengWangKac/BoltzmannHSUgGlobal.lean) for positive times and [smooth as a curve in Schwartz space](../FengWangKac/BoltzmannHSUgStrong.lean) on the open half-line.

### A uniform entropy threshold from initial ball masses

Fix $\kappa=-\gamma-\nu\ge 2$, $\kappa<j<3$, and a reference Maxwellian $M_{\tau,w}$. Write $m_t(x,r)=\int_{B_r(x)} f_t$. The theorem [ISV.near_morrey](../FengWangKac/BoltzmannMorreyDataChaos.lean) chooses an even moment order $m$ before the size of the data is specified. Given arbitrary finite $W,N$, there are positive $X,\eta$ and a finite $M$ such that

$$
 \sup_{x,\,0<r\le1}r^{-j}m_0(x,r)\le W,\qquad
 \int\langle v\rangle^m f_0(v)\,dv\le N,\qquad H(f_0\mid M_{\tau,w})\le\eta
$$

imply global classical regularity, uniqueness in the stated class, relaxation, a time-independent Gaussian lower bound, the particle estimates and time-uniform entropic chaos. In addition,

$$
 \sup_{t\ge0,\,x,\,0<r\le1} r^{-j}m_t(x,r)\le X,\qquad
 \sup_{t\ge0}\int\langle v\rangle^m f_t(v)\,dv\le M.
$$

The initial regularity and Gaussian hypotheses apply to each datum separately. The constants $X,\eta,M$ require no common density maximum, Fisher information, weak distribution bound or Gaussian parameters. The reference mean is fixed here. The particle rate constants and the Gaussian lower bound can depend on the individual datum.

**Proof.** A [collision reserve](../FengWangKac/BoltzmannElasticFloorThermal.lean) survives small total variation perturbations of the Maxwellian. In each of two fixed balls at least half the volume carries a fixed positive lower bound. At a maximizing center the grazing term is nonpositive on the discarded part. Integrating the loss over the remaining part and bounding the return by its full-ball estimate gives [half of the original dissipation coefficient](../FengWangKac/BoltzmannElasticFloorEstimate.lean).

At radii $r\ge a$ up to one, a total variation error at most $a^3$ gives a cubic ball bound independent of $a$. At radii $a\rho$ below $a$ we propagate a smooth cap bound $a^\kappa\rho^j$. The initial inequality follows from $Wa^{j-\kappa}\le1$. The [induction on radii](../FengWangKac/BoltzmannMorreyDataPropagate.lean) begins at time zero. The combined estimates give quadratic cap growth with a constant depending only on the temperature, independent of the choice of $a$.

This independence closes the argument. For $-3<\alpha<\gamma$, the singular partner weight has inverse power $-2(\alpha+2)<2$. Quadratic cap growth bounds its integral and yields a [uniform increment estimate for high moments](../FengWangKac/BoltzmannSpatialMomentUniform.lean). First choose the moment ceiling strictly above this bound. Then [choose the starting radius](../FengWangKac/BoltzmannMorreyDataRadius.lean) using that ceiling for the velocity tails. Finally choose the entropy tolerance by Pinsker's inequality and entropy dissipation. A [first contact with the moment ceiling](../FengWangKac/BoltzmannMorreyDataBootstrap.lean) is impossible. Continuity of each cap up to a putative first singular time [contradicts terminal concentration](../FengWangKac/BoltzmannMorreyDataContinue.lean). The step $Wa^{j-\kappa}\le1$ and the iteration both use the strict gap in the exponent.

### Initial data at the critical mass exponent

The power $j>\kappa$ can be replaced by the critical exponent itself under two additional controls. Fix a reference Maxwellian $M_{\tau,w}$ and any finite $I\ge1$. In the range $2\le\kappa=-\gamma-\nu<3$, [ISV.near_critical_morrey](../FengWangKac/BoltzmannLogMorreyChaos.lean) gives integers $n,m$ with $m$ even, a bound $B$ and a number $\varepsilon>0$. For every initial moment bound $N$ and every $R>0$ there is an entropy tolerance $\eta>0$ such that the following initial estimates suffice.

$$
 \sup_x\int |v-x|^{-\kappa}f_0(v)\,dv\le I,\qquad
 \sup_{x,\,0<r\le R}(1+|x|)^n r^{-\kappa} m_0(x,r)\le\varepsilon,
$$
$$
 \int\langle v\rangle^m f_0(v)\,dv\le N,\qquad
 H(f_0\mid M_{\tau,w})\le\eta .
$$

The conclusions include the global classical solution, the particle estimates, time-uniform entropic chaos, relaxation and a uniform Gaussian lower bound for each datum. The entire family satisfies
$$
 \sup_{t\ge0,\,x}\int |v-x|^{-\kappa} f_t(v)\,dv\le B,\qquad
 \sup_{t\ge0}\int\langle v\rangle^m f_t(v)\,dv\le M
$$
with $M$ chosen before $R$. In particular $\varepsilon$ is fixed before $R$ and $N$. The entropy tolerance can decrease with $R$. A common bound for a family requires a common positive radius. The inverse moment and the small weighted ball bound are separate hypotheses.

**Proof.** Temporarily bound every truncated potential $\mathcal P_r(t,x)=\int\max(r,|v-x|)^{-\kappa} f_t(v)\,dv$ by $B$. This gives quadratic mass growth. The [moment estimate and entropy inequality](../FengWangKac/BoltzmannLogMorreySupply.lean) give one starting radius $a\le R$ with a small, sufficiently weighted cap bound, and the occupied-volume estimate used above.

At center $y$ the target for the cap at radius $r\le a$ is $(U+|y|)^{-s}r^\kappa$. The [angular parameters](../FengWangKac/BoltzmannLogMorreyPlan.lean) depend on $y$ through $\rho=(U+|y|)^{-1/\theta}$. Write $J=\rho^{-1}\ge2$ for the enlargement and $Q$ for the localization parameter. If $QJr\ge a$, the estimate at $a$ gives the target by spending a fixed number of velocity powers. Otherwise the [localized comparison](../FengWangKac/BoltzmannLogMorreyLocalized.lean) needs only the initial cap and the estimate at $Jr$ for centers within $5QJr$ of $y$. The weights there differ by a factor at most two. This [induction](../FengWangKac/BoltzmannLogMorreyCascade.lean) keeps the exact power $\kappa$.

The [short-time comparison](../FengWangKac/BoltzmannLogMorreyWindow.lean) has an amplification factor independent of $B$. Its duration $\delta$ can depend on $B$. For any $t>0$ use the radius $b=\min\{a,(t/\delta)^{1/\nu}\}$. Throughout $[t-\delta b^\nu,t]$ the potential at $b$ is bounded in terms of the initial inverse moment or the thermal comparison at $a$. The weighted cap bound on this interval gives a [power improvement below that radius](../FengWangKac/BoltzmannMorreyDataWaiting.lean). Summing the small scales [improves the pressure ceiling to $B-1$](../FengWangKac/BoltzmannLogMorreyRefinement.lean). On a compact classical interval, a [uniform truncation](../FengWangKac/BoltzmannLogMorreyTruncate.lean) and continuity at the truncation radius close the bootstrap. The [closed estimates](../FengWangKac/BoltzmannLogMorreyClosed.lean) persist up to a putative finite terminal time. The power improvement there contradicts [terminal concentration](../FengWangKac/BoltzmannLogMorreyContinue.lean).

### Critical stability around any global classical solution

Let $g$ be a global classical solution for the same collision law, with $g_0$ satisfying the datum assumptions. The theorem [ISV.critical_stability](../FengWangKac/BoltzmannCriticalStabilityChaos.lean) applies for $2\le\kappa=-\gamma-\nu<3$. Fix an arbitrary inverse moment budget $I\ge1$. There are integers $n,m$ with $m$ even, a bound $B$ and a threshold $\varepsilon_0>0$. For each moment bound $N$ there is a bound $M$. For every radius $R>0$ there is $V\ge1$ such that for every $\varepsilon>0$ there is $\delta>0$ with the following property.

Assume the same individual datum hypotheses and
$$
 \sup_x\int |v-x|^{-\kappa}f_0(v)\,dv\le I,\qquad
 \sup_{x,\,0<r\le R}(1+|x|)^n r^{-\kappa} m_0(x,r)\le\varepsilon_0,
$$
$$
 \int\langle v\rangle^m f_0(v)\,dv\le N,\qquad \|f_0-g_0\|_1\le\delta.
$$
Then the global classical solution, uniqueness, quantitative particle estimates, uniform entropic chaos, Gaussian floor and relaxation all hold. In addition to the inverse and velocity moment bounds $B,M$ above, one has
$$
 \sup_{t\ge0}\|f_t-g_t\|_1\le\varepsilon,\qquad
 \|f_t\|_\infty\le\max\{V,(\alpha t/2)^{-1/\alpha}\}\quad(t>0),
 \qquad \alpha=\frac{\nu}{3-\kappa}.
$$
The smoothing bound is uniform over the family, even when the initial maxima are unbounded. No relative entropy smallness or matching of the collision invariants is assumed. Uniformity of chaos for each law concerns time. The theorem does not bound the particle rate constants uniformly over this family.

**Proof.** The reference has a finite global maximum bound and a uniform Gaussian lower bound. [Small $L^1$ error](../FengWangKac/BoltzmannCriticalStabilityBackground.lean) gives both the occupied sets and a cubic growth estimate at large radii. On any interval of proximity the [critical pressure argument](../FengWangKac/BoltzmannCriticalStabilityBootstrap.lean) now propagates the inverse potential and moment bounds.

At a maximum $F=f(v)$ take $\rho=F^{-1/(3-\kappa)}$, so $F\rho^3=\rho^\kappa$. The [loss bound](../FengWangKac/BoltzmannSharpCoolingLoss.lean) is $C(B)F^\alpha$. Choose a collision angle of order $\rho/(U\langle v\rangle^j)$ with $j\nu\ge3$. A bounded subdensity with fixed mass on a bounded set yields a [negative contribution](../FengWangKac/BoltzmannSharpCoolingCollision.lean) of order $U^\nu F^{1+\alpha}$. First take $U$ large enough to absorb the loss. Then the [weighted cap bound](../FengWangKac/BoltzmannSharpCoolingReturn.lean) makes the return term small, using only the radius $2\rho$ and a weight of degree at least $3j$. The resulting [drift inequality](../FengWangKac/BoltzmannSharpCoolingDrift.lean) is $Q(f,f)(v)\le-F^{1+\alpha}$ above a fixed threshold. Comparison of $F^{-\alpha}$ with a linear function of time gives the [stated bound](../FengWangKac/BoltzmannSharpCoolingRate.lean).

Choose a single sufficiently late comparison time $s\ge1$ using relaxation of $g$. Finite-time stability gives proximity up to $s$ on each classical interval reaching it. The uniform maximum and fourth moment bounds at $s$ turn small $L^1$ distance to the equilibrium of $g$ into small relative entropy. Entropy dissipation and Pinsker's inequality [preserve proximity thereafter](../FengWangKac/BoltzmannCriticalStabilityHorizon.lean). This fixes the [initial tolerance independently of the classical lifespan](../FengWangKac/BoltzmannCriticalStabilityStability.lean). If that lifespan were finite, the uniform positive-time bound would imply cubic growth on its final half. Continuity of each cap carries this estimate to the endpoint and [excludes concentration](../FengWangKac/BoltzmannCriticalStabilityContinue.lean).

### Stability without an inverse moment bound

[ISV.critical_mass_stability](../FengWangKac/BoltzmannFarDecayChaos.lean) removes the inverse moment hypothesis from the preceding stability statement. Fix the collision law, the spherical criterion and a global classical solution $g$ as above. One can choose integers $n,m$ with $m$ even, $B\ge1$ and $\varepsilon_0>0$ from these objects alone. For any $N$ choose $M$, then for any $R>0$ choose $V\ge1$. Given $\varepsilon>0$, there is $\delta>0$ such that the individual datum assumptions and
$$
 \sup_{x,\,0<r\le R}(1+|x|)^n r^{-\kappa}m_0(x,r)\le\varepsilon_0,\qquad
 \int\langle v\rangle^m f_0(v)\,dv\le N,\qquad \|f_0-g_0\|_1\le\delta
$$
give global classical existence and all the particle and relaxation conclusions. The family satisfies
$$
 \sup_{t\ge0}\|f_t-g_t\|_1\le\varepsilon,\qquad
 \sup_{t\ge0}\int\langle v\rangle^m f_t(v)\,dv\le M,\qquad
 \sup_{t\ge0,\,x,\,r>0}r^{-\kappa}m_t(x,r)\le B,
$$
$$
 \|f_t\|_\infty\le\max\{V,(\alpha t/2)^{-1/\alpha}\},
 \qquad \alpha=\nu/(3-\kappa),\quad t>0.
$$
The mass bound includes time zero. A common inverse moment at time zero does not follow by summing this bound over dyadic scales.

**The far integral.** At cap radius $r$ and center $x$, let $d=|x-w|$ be the distance to a far collision partner. Fix a splitting radius $Lr$, with $L=J^6$, and set $Z=r^{-1/6}$. In the [angular estimate for each partner](../FengWangKac/BoltzmannFarDecayPartner.lean) take
$$
 A^6r=\min\{d,1\},\qquad Q=Z^3,\qquad J\le A\le Z.
$$
The term $A^5/A^6$ costs at most $A^{-\nu}$ since $\nu<1$. The terms with $A/Q$ and $Q^{-\nu}$ obey the [same estimate](../FengWangKac/BoltzmannFarDecayFee.lean) when the global cap bound costs at most $Z^\nu$ times the local one. The occupied-set dissipation is unchanged. Put $\lambda=\nu/6$. Then
$$
 A^{-\nu}d^{-\kappa}\le r^\lambda(d^{-\kappa-\lambda}+1),\qquad
 r^\lambda\int_{d>Lr}(d^{-\kappa-\lambda}+1)f(w)\,dw\le C L^{-\lambda}.
$$
The [shell sum](../FengWangKac/BoltzmannFarDecaySummable.lean) only uses critical mass control at radii at least $Lr$ and unit mass. This removes the logarithmic loss from the truncated inverse potential.

**Closing the induction.** Write $Y=U+|y|$ for the velocity weight at the localization center. Choose $K=Y^k$ for the deflection angle $Kr$, a larger observation radius $Y^b r$ with $b=k+2$, $J=Y^j$, and the target $Y^{-s}r^\kappa$. After canceling $r^\kappa$, the negative term has size $Y^{-3-k\nu-s}$. The [three error terms](../FengWangKac/BoltzmannFarDecayErrors.lean) are of strictly lower order for
$$
 b\kappa+3<3k,\qquad b\kappa+3+k\nu<j\nu,\qquad
 36j+2b\kappa+3+k\nu<s.
$$
The first choice is possible since $\kappa<3$. Choose $p>6j$ with $p\nu>s$. When $Y^{6p}r$ is at most the starting radius, all angular and spatial restrictions hold for a large fixed offset $U$. For larger $r$ use the estimate at the starting radius with a higher velocity weight. The [induction](../FengWangKac/BoltzmannFarDecayDescent.lean) at $r$ uses only radii at least $2r$ in its induction hypothesis.

A [first contact argument for the moment](../FengWangKac/BoltzmannFarDecayMoment.lean) closes the starting estimate. The [peak argument](../FengWangKac/BoltzmannFarDecayPeak.lean) also uses just ball masses, since the exterior loss is summable with exponent $\nu$. This yields [positive-time smoothing](../FengWangKac/BoltzmannFarDecayInterval.lean) and lets the finite comparison time, entropy argument and exclusion of finite lifespan apply as above. General strictly supercritical data need not come with a reference satisfying this quantitative proximity assumption.

### Small entropy without a common peak or Fisher bound

Fix the collision parameters in the strictly supercritical range and choose

$$
 \frac{3}{3+\gamma+\nu}<p<\frac{3}{3+\gamma}.
$$

There is an even moment order $m$ such that the following bounds on a family of initial data suffice for a [common positive classical lifespan](../FengWangKac/BoltzmannThermalTailLocal.lean):

$$
 \sup_{M\ge1}M^p|\{v:f_0(v)>M\}|\le W,\qquad
 \int\langle v\rangle^m f_0(v)\,dv\le N .
$$

Here $W,N$ can be arbitrarily large. Every datum still satisfies the original regularity and Gaussian assumptions individually. The constants $C,a,L$ can vary freely within the family. In particular the common lifespan requires no uniform estimate on the initial maximum or the Fisher information.

For each temperature $\tau>0$, [ISV.near_weak](../FengWangKac/BoltzmannThermalTailChaos.lean) gives $\eta>0$ and $X'>0$ uniform in this family and the mean $w$. If $H(f_0\mid M_{\tau,w})\le\eta$, then the classical solution exists globally, satisfies the particle rates and time-uniform entropic chaos, relaxes to equilibrium and admits a time-independent Gaussian lower bound. In addition,

$$
 \sup_{t\ge0}\ \sup_{M>0} M^p|\{v:f_t(v)>M\}|\le X'.
$$

The particle rate constants and the Gaussian lower bound may depend on the individual datum. The entropy condition for this global conclusion is essential to the proof.

**Proof.** Put $E_M(t)=\int (f_t-M)_+$. Choose $X$ large enough that $E_M(0)\le 2^{-p}X M^{1-p}$ for every $M>0$. The target $E_M(t)\le X M^{1-p}$ implies a [cubic bound](../FengWangKac/BoltzmannThermalTailLayer.lean)

$$
 \int f_t^3\le B=4+\frac{64X}{1-2^{3-p}} .
$$

Indeed the increase from clipping at $2M$ to clipping at $4M$ is at most $64M^2 E_M(t)$. Start with $M=1$ and sum over dyadic levels. Until the cubic integral reaches $B+1$, [the moment estimate](../FengWangKac/BoltzmannHSLkCubic.lean) bounds the needed velocity moment using only $N,B$ and the kinetic exponent. With these constants the [angular escape comparison](../FengWangKac/BoltzmannThermalTailStep.lean) propagates the target at every level above one fixed $V$ provided it holds up through $V$. At levels at most one the clipped potential uses [only the mass](../FengWangKac/BoltzmannThermalTailLoss.lean).

The intermediate levels are controlled on a short interval by the moving threshold estimate. For the global assertion, take $X\ge \|M_{\tau,w}\|_\infty^{p-1}$ as well. Below the thermal peak the mass suffices. Above it and up to $V$, [entropy monotonicity and Pinsker's inequality](../FengWangKac/BoltzmannThermalTailGlobal.lean) give $E_M(t)\le\sqrt{2\eta}\le V^{1-p}$. Thus the [first contact with the cubic ceiling](../FengWangKac/BoltzmannThermalTailBootstrap.lean) is impossible. If the lifespan were finite within the interval of control, continuity in $L^1$ would give the [same excess bound at the terminal slice](../FengWangKac/BoltzmannThermalTailContinue.lean). This contradicts the concentration necessary there, since $3-3/p>-\gamma-\nu$.

### A common bound at positive times

In the same range choose any

$$
 1-p(1+\gamma/3)<\alpha<p\nu/3 .
$$

The interval is nonempty precisely because $p(3+\gamma+\nu)>3$. Increasing the moment order if needed, there is a constant $M$ such that

$$
 \|f_t\|_\infty\le \max\{M,(\alpha t/2)^{-1/\alpha}\}.
$$

[Cooling.initial](../FengWangKac/BoltzmannThermalCoolingInitial.lean) gives this estimate throughout the common interval for general data. [ISV.near_smoothing](../FengWangKac/BoltzmannThermalCoolingGlobal.lean) gives it for all $t>0$ under the small entropy hypothesis, together with all the conclusions of the preceding theorem. In both cases the moment order is fixed before the initial bounds. The exponent $3/(p\nu)$ in the time singularity can be approached from above. The proof does not reach that endpoint.

To see the mechanism let $F=f_t(v)$ be the value at a maximum, $k=\alpha/\nu$, and $\theta=1+\gamma/3$. The propagated excess estimate gives a [loss bound](../FengWangKac/BoltzmannThermalCoolingLoss.lean) of order $F^{1-p\theta}$. At the angular scale $r=F^{-k}/(U\langle v\rangle^j)$ with $j\nu\ge3$, the required smallness for [angular return](../FengWangKac/BoltzmannThermalCoolingBand.lean) is

$$
 64R\int_{B(v,4(1+R)\langle v\rangle r)} f_t(w)\,dw\le F r^3
$$

with a fixed geometric factor in the ball radius. In fact the ball radius used in the proof is at most $F^{-k}$. For $3-1/k<m<3-3/p$, [interpolation with the velocity moment](../FengWangKac/BoltzmannThermalCoolingMass.lean) gives $\langle v\rangle^{3j}\int_{B(v,s)} f_t\le C s^m$ for $0<s\le1$. Since $-km<1-3k$, this suffices uniformly in $v$. The resulting [peak drift](../FengWangKac/BoltzmannThermalCoolingDrift.lean) is at most $-F^{1+\alpha}$ for large $F$. A [linear barrier for $f^{-\alpha}$](../FengWangKac/BoltzmannThermalCoolingInverse.lean) yields the estimate.

### Simultaneous perturbations at the moving critical exponent

[ISV.critical_mass_neighborhood](../FengWangKac/BoltzmannKineticBandChaos.lean)
allows both the initial law and the kinetic exponent to change in the
[critical mass stability theorem](#stability-without-an-inverse-moment-bound).
Fix a global classical reference $q^0$ at $\gamma_1+\nu\le-2$ under the
datum and sphere assumptions. The choices are
$$
 \exists n,k\in\mathbb N\ \exists B\ge1\ \exists\epsilon_0>0,\quad \forall N\ \exists M,\quad
 \forall R>0\ \exists V,\quad \forall\epsilon>0\ \exists\delta,d>0 .
$$
Here $n,k$ are natural numbers and $B,V\ge1$. For every admissible
$\gamma$ with $|\gamma-\gamma_1|<d$ and $\kappa=-(\gamma+\nu)\ge2$,
assume the datum and sphere hypotheses at $\gamma$, the initial moment
of order $2(k+6)$ at most $N$, $\|f-q^0_0\|_1\le\delta$ and
$$
 (1+|x|)^n\int_{\overline B(x,r)} f(v)\,dv\le\epsilon_0 r^\kappa
 \qquad (x\in\mathbb R^3,\ 0<r\le R).
$$
Then the solution exists globally with the particle conclusions, uniform
entropy chaos, relaxation and a uniform Gaussian lower bound. Its distance
to $q^0_t$ stays at most $\epsilon$ in $L^1$ at every time. The same
moment stays at most $M$, the ball masses are bounded by $B r^\kappa$,
and the positive-time density bound is $\max(V,(\alpha t/2)^{-1/\alpha})$
with $\alpha=\nu/(3-\kappa)$.

The [collision estimates](../FengWangKac/BoltzmannKineticBandComparison.lean)
use the worst exponent on a fixed kinetic interval, so one choice of
[thresholds and moment orders](../FengWangKac/BoltzmannKineticBandRegimes.lean)
works throughout the interval. The exponent in the data and the smoothing
law still varies with $\gamma$. The [joint stability argument](../FengWangKac/BoltzmannKineticBandStability.lean)
uses finite-time comparison and relaxation at large times. The restriction
to a neighborhood enters through this comparison.

### Perturbing the initial law and kinetic exponent together

Fix the angular law and an exponent $\gamma_1$ with $\gamma_1+\nu\le-2$.
Let $q^0$ be any global classical solution at $\gamma_1$ whose initial
density satisfies the datum assumptions. Assume the sphere inequality at
$\gamma_1$. Choose

$$
\frac{3}{3+\gamma_1+\nu}<p<\frac{3}{3+\gamma_1}.
$$

[ISV.weak_neighborhood](../FengWangKac/BoltzmannWeakNeighborhoodChaos.lean)
selects a single moment order $2(n+6)$. For any $W,N$ there is $X>0$.
Given $\varepsilon>0$, there are $\delta,d>0$ such that the following
hypotheses suffice, in addition to the original datum, angular and
sphere hypotheses at the perturbed exponent:

$$
\begin{aligned}
&|\gamma-\gamma_1|<d,\qquad \gamma+\nu<-2,\qquad
\|f-q^0_0\|_1\le\delta,\\
&\sup_{M\ge1}M^p|\{f>M\}|\le W,\qquad
\int\langle v\rangle^{2(n+6)}f(v)\,dv\le N .
\end{aligned}
$$

The perturbed solution is global and classical. It satisfies the particle
estimates, relaxation, a uniform Gaussian lower bound and time-uniform
entropic chaos. For **every** $t\ge0$,

$$
\|q_t-q^0_t\|_1\le\varepsilon,\qquad
\sup_{M>0}M^p|\{q_t>M\}|\le X.
$$

The perturbed laws need no common peak, Fisher information, Gaussian
parameters or derivative bounds. The constants in the particle estimates
can still depend on the individual law. At $\gamma_1+\nu=-2$,
[ISV.weak_crossing](../FengWangKac/BoltzmannWeakNeighborhoodCritical.lean)
constructs the reference from **arbitrary admissible data**. The width
of the strictly supercritical interval may depend on those data.

The [reference estimates](../FengWangKac/BoltzmannWeakNeighborhoodReference.lean)
follow from uniqueness on regular intervals and eventual regularity.
The [choice of constants](../FengWangKac/BoltzmannWeakNeighborhoodInterval.lean)
uses a closed kinetic interval strictly inside the two inequalities for $p$.
[Finite-time comparison](../FengWangKac/BoltzmannWeakNeighborhoodDistance.lean)
keeps the solution close up to a time when the reference is near its
Maxwellian. At that time the [entropy estimate](../FengWangKac/BoltzmannWeakNeighborhoodEntry.lean)
uses the common cubic and fourth moment bounds. Monotonicity and Pinsker's
inequality then [extend the comparison](../FengWangKac/BoltzmannWeakNeighborhoodHorizon.lean)
to all subsequent times. The [continuation argument](../FengWangKac/BoltzmannWeakNeighborhoodStability.lean)
closes the bounds on stopped solutions before passing to a global trajectory.

### Uniform regularity from ball mass above dimension two

Fix the angular law with $0<\nu<1$, a Maxwellian with temperature
$\tau>0$ and mean $w$, a lower bound $c_0 e^{-A_0 |v|^2}$ with
$c_0,A_0>0$, and $W\ge 1$. Write $\kappa=-\gamma-\nu$ and
$m_s(f)=\int\langle v\rangle^s f(v)\,dv$.
Assume the individual datum and spherical hypotheses and the same
conserved quantities as the Maxwellian.

* For each $j>2$, [ISV.morrey_crossing](../FengWangKac/BoltzmannMassCrossingMorrey.lean)
  applies if the initial density satisfies the stated lower bound and
  $\int_{B_r(x)} f\le W r^j$ for every $x$ and $0<r\le1$.
  Choose an even order $s_0$. Given a bound $N_0$ on $m_{s_0}(f)$,
  choose a second even order $s_1$. For every bound $N_1$ on
  $m_{s_1}(f)$ there are $d>0$ and $B,V\ge1$ common to this class.
* [ISV.critical_mass_crossing](../FengWangKac/BoltzmannMassCrossingCritical.lean)
  allows the initial bound $W r^\kappa$ at the moving critical
  exponent. Choose $n,s_0$ and $\varepsilon_0>0$ (with $n$ a natural number
  and $s_0$ even). Given $N_0$ and a common $R>0$, choose $s_1$,
  then for each $N_1$ choose $d,B,V$ as above. In this case also assume
  $(1+|x|)^n\int_{B_r(x)}f\le\varepsilon_0 r^\kappa$ for every
  center and $0<r\le R$.

Throughout $2<\kappa\le2+d$ both theorems give global classical
solutions, the particle estimates, time-uniform entropic chaos,
relaxation and a uniform-in-time Gaussian lower bound. They give

$$
\int_{B_r(x)} f_t \le B r^\kappa\quad(t\ge0,\ r>0),\qquad
\|f_t\|_\infty\le \max\{V,(\alpha t/2)^{-1/\alpha}\}
\quad(t>0),\qquad \alpha=\frac{\nu}{3-\kappa}.
$$

The width and these upper estimates are uniform over the indicated
class. The particle error constants may depend on the individual data.
There is no common initial peak, weak velocity norm, Fisher information,
small entropy or proximity assumption.

The [local existence argument](../FengWangKac/BoltzmannMassCrossingLifespan.lean)
works on every fixed band $2\le\kappa\le-\gamma_0-\nu$ with
$\gamma_0>-3$. It does not require fixing momentum and energy.
Under a provisional quadratic ball bound, the
[Gaussian comparison](../FengWangKac/BoltzmannSpatialFloorGaussian.lean) and
[cap variation estimate](../FengWangKac/BoltzmannSpatialStartVariation.lean)
give a common lower bound and control the large radii on a common
interval. A moment estimate and the angular dissipation inequality
control the small radii. The resulting strict improvement closes the
continuation argument. Smoothing then gives a common peak at a fixed
positive time. [Fisher creation](../FengWangKac/BoltzmannMassCrossingFisher.lean)
at this time permits a [restart](../FengWangKac/BoltzmannMassCrossingRestart.lean)
in the uniform global strip. To obtain the unweighted version, choose
$2<-\gamma_0-\nu<j$ and use the extra power of $r$ and the first
moment bound to control all weighted small balls simultaneously.

### A common lower bound on one ball

[ISV.core_morrey_crossing](../FengWangKac/BoltzmannCoreCrossingMorrey.lean)
and [ISV.core_critical_crossing](../FengWangKac/BoltzmannCoreCrossingCritical.lean)
retain the two strip conclusions above if the shared Gaussian lower
bound is replaced by

$$
 f(v)\ge c_0>0\qquad (|v|\le16).
$$

The individual datum hypotheses remain in force. In particular the
Gaussian parameters in each datum can vary. Neither the width of the
strip nor the upper estimates require a common initial lower tail.

* Under a provisional quadratic ball bound the loss at a cap contact is
  bounded by a constant times the cap height. Subtracting a spatially
  constant linear function of time from the initial cap gives a
  [lower bound](../FengWangKac/BoltzmannSpatialFloorCore.lean) of
  $c_0/4$ on the ball of radius ten on a common interval. Both partner
  balls lie inside it. This supplies the collision estimate up to the
  [common existence time](../FengWangKac/BoltzmannCoreCrossingLifespan.lean).
* [SpatialFloor.create](../FengWangKac/BoltzmannSpatialFloorCreation.lean)
  turns a persistent positive unit ball and a quadratic mass bound into
  a Gaussian lower bound after any positive delay. For $0<\delta\le1$
  the expansion steps take times $\delta 2^{-j}/32$. They increase
  the radius by a factor approaching $\sqrt 2$. A retained angular
  interval pays for the growth of the lower comparison function.
  The heights remain at least $\exp(-C2^j)$, yielding a Gaussian on
  the whole space after time $\delta/16$.
* At the common time $T\le1$, use $\delta=T$ and
  [create weighted Fisher information](../FengWangKac/BoltzmannCoreCrossingFisher.lean)
  on the translated interval $[T/16,T]$. The moment orders are chosen
  before the newly obtained Gaussian constants. The restart uses the
  same conserved quantities and the same terminal estimates as above.

### A common Morrey strip without entropy control

Fix an angular law satisfying the power bounds with $0<\nu<1$, a
Maxwellian of temperature $\tau>0$ and mean $w$, and $W\ge1$. All data
are individually admissible and have the collision invariants of that
Maxwellian. Write $m_t(x,r)=\int_{\overline B_r(x)} f_t(v)\,dv$ and
$\kappa=-\gamma-\nu$. Choose **one fixed exponent**
$2<\eta<3-\nu$ before varying $\gamma$.

* [ISV.uniform_morrey_crossing](../FengWangKac/BoltzmannTransverseCrossingMorrey.lean)
  takes $j>\eta$ and assumes $m_0(x,r)\le Wr^j$ for all $x$ and
  $0<r\le1$. There exists $k$ such that for each bound $N_0$ on the
  moment of order $2(k+6)$ one can choose $m$. For each bound $N_1$
  on the moment of order $2(m+6)$ the theorem gives $0<d\le\eta-2$
  and $B,V\ge1$.
* [ISV.uniform_light_crossing](../FengWangKac/BoltzmannTransverseCrossingLight.lean)
  allows $m_0(x,r)\le Wr^\eta$. Choose $n,k$ and $\varepsilon>0$
  before $N_0$ and the radius $R>0$. Assume also
  $(1+|x|)^n m_0(x,r)\le\varepsilon r^\eta$ for every $x$ and
  $0<r\le R$. Then choose $m$ and, for every $N_1$, obtain $d,B,V$
  as above.

For $2<\kappa\le2+d$ under the spherical criterion, both theorems give
global classical regularity, uniqueness in the stated class, quantitative
particle estimates, relaxation to equilibrium, a time-independent Gaussian
lower bound and time-uniform entropic chaos. The following two estimates
are common to the family, with $\alpha=\nu/(3-\eta)$.
$$
 m_t(x,r)\le B r^\eta\quad(t\ge0,\ r>0),\qquad
 \|f_t\|_\infty\le\max\{V,(\alpha t/2)^{-1/\alpha}\}\quad(t>0).
$$
The entropy, Fisher information, initial maximum and Gaussian constants
may vary without common bounds. The proof gives no uniform positive lower
bound on $d$ as the mass or moment bounds deteriorate.

**A geometric estimate.** By conservation of energy, one fixed ball
contains three quarters of the mass. At any $x$ put $X=1+|x|$.
[Partner selection](../FengWangKac/BoltzmannTransverseMassSupply.lean)
gives $0\le g\le f$ of mass at least $1/2$ supported on
$X/M\le|x-w|\le MX$ using a ball estimate down to a coarse radius $\rho$.
For $e_w=(x-w)/|x-w|$, set
$$
 A(z)={\bf1}_{|z|\le R}\int g(w){\bf1}_{|e_w\cdot z|\le a}\,dw .
$$
When $a/R\ge\rho$, the [second moment bound](../FengWangKac/BoltzmannTransverseMassSquare.lean)
is $\int A^2\le C X^2 R a^2$. Indeed a tube of radius $h$ about a
line has mass at most $C MX h^{\eta-1}$ above the cutoff. The
[dyadic sum](../FengWangKac/BoltzmannTransverseMassSum.lean) for the
truncated reciprocal distance converges since $\eta>2$. Applied to
the [intersection of two strips](../FengWangKac/BoltzmannTransverseMassAngle.lean)
this controls the integral over both partners. For $0\le F\le H$ supported
in the ball and any $s>0$ it follows that
$2s\int FA\le\int F+C s^2 H X^2 R a^2$.

**Propagation and smoothing.** At a local cap maximum, apply this
estimate to a spatial average of the density. After integration in the
partner, the [signed estimate](../FengWangKac/BoltzmannTransverseMassCharge.lean)
retains a fixed fraction of the loss. The remainder has the inverse cube
of the angular separation parameter. This gives
[small-scale propagation](../FengWangKac/BoltzmannTransverseDecayPropagation.lean)
at the fixed exponent $\eta$ whenever $\kappa\le\eta$.

At a density maximum the return lies on the plane perpendicular to $e_w$.
Take $n$ separated subintervals in $(r,2r]$ and $n$ tangent directions.
The resulting $n^2$ [disjoint recoil balls](../FengWangKac/BoltzmannTransversePeakPacking.lean)
lie in a strip of width parameter $a=r/(8Mn)$ and radius $8MXr$.
Frame invariance identifies the integrals over the different directions.
Continuity determines how large $n$ must be for each slice. The
[averaged bound](../FengWangKac/BoltzmannTransversePeakAverage.lean)
is independent of $n$ because $n^2a^3$ is proportional to $r^2 a$.
[Angular integration](../FengWangKac/BoltzmannTransversePeakQuadrature.lean)
now gives dissipation of order $r^{-\nu} f(x)/X^3$ when
$X^3m_t(x,8MXr)\le c f(x)r^3$. Combining this with weighted lightness
yields [positive-time smoothing](../FengWangKac/BoltzmannTransversePeakSmooth.lean).
On the [common existence interval](../FengWangKac/BoltzmannTransverseCrossingLifespan.lean)
these bounds supply the hypotheses for weighted Fisher creation away
from zero and a [global restart](../FengWangKac/BoltzmannTransverseCrossingStrip.lean).

### Morrey strips with an entropy bound and no common floor

Fix the angular law with $0<\nu<1$, the collision invariants of a Maxwellian
of positive temperature, $W\ge1$ and **any** finite upper bound
$\int f\log f\le H$. The data are individually admissible and the
spherical criterion holds. Put $\kappa=-\gamma-\nu$.

* [ISV.entropy_morrey_crossing](../FengWangKac/BoltzmannDiffuseCrossingMorrey.lean)
  assumes $\int_{B_r(x)} f\le Wr^j$ for a fixed $j>2$, all centers and
  $0<r\le1$. Choose a first order $2(k+6)$, then for each moment bound
  $N_0$ at that order choose a second order $2(m+6)$. For each bound
  $N_1$ at the latter order there exist $d>0$ and $B,V\ge1$.
* [ISV.entropy_critical_crossing](../FengWangKac/BoltzmannDiffuseCrossingCritical.lean)
  uses $Wr^\kappa$ instead. Choose $n,k$ and $\varepsilon>0$ before the
  first moment bound $N_0$ and the radius $R>0$. For those choices select
  $m$, and then for every $N_1$ choose $d,B,V$ as above. Require also
  $(1+|x|)^n\int_{B_r(x)} f\le\varepsilon r^\kappa$ for all centers
  and $0<r\le R$.

On $2<\kappa\le2+d$ both give the global classical and quantitative
particle conclusions, relaxation, a Gaussian floor for all times and
time-uniform entropic chaos. The common bounds are
$$
 \int_{B_r(x)}f_t\le Br^\kappa\quad(t\ge0,\ r>0),\qquad
 \|f_t\|_\infty\le\max\{V,(\alpha t/2)^{-1/\alpha}\}
 \quad(t>0),\qquad \alpha=\frac{\nu}{3-\kappa}.
$$
There is no common initial peak, Fisher bound, weak density norm or
pointwise lower bound. The width may shrink with the entropy budget.
The Gaussian and particle constants may depend on the individual datum.

**Proof.** On each stopped classical interval, entropy dissipation and
conservation of energy give a common upper bound on the integral of
$$
 f_t\log f_t+2|v|^2f_t+\exp(-|v|^2).
$$
This [nonnegative function](../FengWangKac/BoltzmannDiffuseEntropy.lean)
dominates both $|v|^2f_t$ and $f_t\log f_t$. Remove high velocities and
high densities, then discard a low density level in the remaining ball.
[Uniformly in the center](../FengWangKac/BoltzmannDiffuseOccupancy.lean)
one can still remove a ball of radius $\rho>0$ and find volume
$\delta>0$ inside $|w|\le M$ where $f_t(w)\ge cM^3$. Here $M\ge1$
and $c>0$ are common to the class. This set can vary with time and
the center. Its occupation passes to the almost everywhere representative.

At a local cap maximum write $X=1+|x|$. In the collision integral
[replace](../FengWangKac/BoltzmannDiffuseDamping.lean) $X,K$ by
$MX,K/M$. The return samples the same ball of radius $32XKr$.
The angular cost grows by $M^{3+\nu}$ and the occupied volume supplies
a fixed positive loss. The [choice of scales](../FengWangKac/BoltzmannDiffuseFine.lean)
ensures $K\ge M$ and $Lr\le\rho$. The
[critical mass induction](../FengWangKac/BoltzmannDiffusePropagation.lean)
and peak estimate now give a
[common lifespan](../FengWangKac/BoltzmannDiffuseCrossingLifespan.lean).
The peak on the last three quarters and the propagated fourth moment
give a delayed Gaussian lower bound. The
[weighted Fisher estimate](../FengWangKac/BoltzmannDiffuseCrossingFisher.lean)
on the last half allows a
[restart](../FengWangKac/BoltzmannDiffuseCrossingStrip.lean) on the common strip.

### A common strip from distribution and moment bounds alone

[ISV.entropy_distribution_crossing](../FengWangKac/BoltzmannFreeDataEntropyChaos.lean)
fixes the power angular law, $0<\nu<1$, and the mass, momentum and energy
of a Maxwellian of temperature $\tau>0$ and mean $w$. Choose
$$
3<p<\frac3{1-\nu},\qquad
1-\frac{p(1-\nu)}3<\alpha<\frac{p\nu}3.
$$
There exists $n$ such that for every $W,N_0$ there exists $m$ such that
for every $N_1$ there are $d,X,M>0$ common to the following class.
The kinetic power is very soft, the sphere criterion holds, and
$0<\sigma=-2-\gamma-\nu\le d$. The admissible initial data obey
$$
\sup_{V\ge1}V^p|\{f>V\}|\le W,\qquad
\int\langle v\rangle^{2(n+6)} f\,dv\le N_0,\qquad
\int\langle v\rangle^{2(m+6)} f\,dv\le N_1.
$$
The solution is global, unique in the stated classical class, relaxes
to equilibrium and has the particle estimates and time-uniform entropic
chaos. Moreover,
$$
\sup_{t\ge0,V>0} V^p|\{f_t>V\}|\le X,\qquad
\|f_t\|_\infty\le\max\{M,(\alpha t/2)^{-1/\alpha}\}\quad(t>0).
$$
Each datum still has its own Gaussian bounds and logarithmic regularity.
Their constants and the initial Fisher information do not enter the common
strip or the two upper estimates. The theorem allows the lower bound and
particle constants in the conclusions to depend on the datum.

The [entry estimate](../FengWangKac/BoltzmannFreeDataEntry.lean)
uses the distribution bound to control the cubic norm and to bound the
peak on the last three quarters of a common short interval. On this
window the entropy argument below supplies a common Gaussian floor.
[Delayed Fisher creation](../FengWangKac/BoltzmannFreeDataCreate.lean)
first gives ordinary Fisher control at the restart. This determines
the weight required for the terminal estimate. A second application at
that weight explains the order of the moment choices.
[Continuation](../FengWangKac/BoltzmannFreeDataUnfloored.lean)
restarts the classical estimates and retains the original particle law.

### A Gaussian lower bound from the peak and fourth moment

[EntropySeed.gaussian](../FengWangKac/BoltzmannEntropyTimeSeedGaussian.lean)
applies to every classical logarithmic solution on a stopped interval
$[0,T]$ for $-3<\gamma\le-2$ and a fixed power angular kernel of order
$0<\nu<1$. Suppose
$$
\sup_{0\le t\le T}\|u_t\|_\infty\le M,\qquad
\sup_{0\le t\le T}\int \langle v\rangle^4 u_t(v)\,dv\le J.
$$
For every $\delta>0$ there are $c,A>0$ common to the class such that
$u_t(v)\ge c\exp(-A|v|^2)$ for every $\delta\le t\le T$ and every $v$.
They are independent of the kinetic power, stopping time, initial
Fisher information and individual lower and derivative bounds.
There is no sphere gap condition for this estimate. Here $M$ and $J$
are bounds **along the interval**. The global application above first
obtains them on a positive-time window.

**Compactness at bounded entropy production.** Let $D(f)$ be the
entropy dissipation rate. At a slice with $D(f)\le K$, choose one
[cutoff angular law](../FengWangKac/BoltzmannEntropyCompactCutoff.lean)
below the original law, with total mass $m$ as large as needed.
The associated Maxwell gain probability $G(f)$ satisfies
$$
\left|\int \psi\,dG(f)-\int\psi f\right|
 \le 36a\int \langle v\rangle^3 f(v)\,dv+\frac{4D(f)}{a\,m}
 \qquad (a>0,\ |\psi|\le1).
$$
The [soft speed estimate](../FengWangKac/BoltzmannEntropyCompactCharge.lean)
uses $(1+|v-w|^3)|v-w|^\gamma\ge1$ off the diagonal. Choose $a$ small,
then $m$ large. This gives [uniform approximation](../FengWangKac/BoltzmannEntropyCompactApproximation.lean)
for all bounded measurable tests on the class.

Write $F=\widehat f$ and $\xi^\pm=(\xi\pm|\xi|\sigma)/2$.
[Gaussian pairing](../FengWangKac/BoltzmannEntropyCompactEnergy.lean)
bounds $\int |F|^2$ by $(2\pi)^3 M$. For the normalized angular average,
the moment bound gives a common modulus of $F$. Averaging around $\xi^-$
on a small fixed ball and then [reversing the order of integration](../FengWangKac/BoltzmannEntropyCompactIncidence.lean)
localizes the angular variable to a cap of vanishing area as
$|\xi|\to\infty$. This proves [uniform decay of the angular average
of $|F(\xi^-)|^2$](../FengWangKac/BoltzmannEntropyCompactSmall.lean).
For $\xi^+$, the half-angle dilation gives an
[integrated bound](../FengWangKac/BoltzmannEntropyCompactLarge.lean)
by $8\int |F|^2$. Bobylev's formula now controls the
[translated pairing against the gain law](../FengWangKac/BoltzmannEntropyCompactGain.lean).
Testing the approximation by $f$ and its translates gives uniform
[$L^2$ translation continuity](../FengWangKac/BoltzmannEntropyCompactSquare.lean).
The fourth moment bounds $\int\sqrt f$ and gives the
[$L^1$ version](../FengWangKac/BoltzmannEntropyCompactL1.lean).

**From one good slice to all later times.** The entropy balance supplies
[a slice of bounded production](../FengWangKac/BoltzmannEntropyTimeSeedSelect.lean)
on every prescribed window. At this slice, denoted by time zero after
translation, the spatial modulus gives a ball with small integrated
density deficit. For $x=u_0(v)$, $y=u_t(v)$ and $d>0$ use
$$
(\sqrt y-\sqrt x)^2\le
 y\log y-x\log x-(1+\log\max(x,d))(y-x)+2\sqrt{dy}.
$$
In the [slope test](../FengWangKac/BoltzmannEntropyTimeSeedPair.lean),
replace $x$ inside the logarithm by a Gaussian convolution at a common
scale. Entropy decay and the [weak time estimate](../FengWangKac/BoltzmannEntropyTimeSeedChange.lean)
give [uniform right continuity in $L^1$](../FengWangKac/BoltzmannEntropyTimeSeedContinuity.lean)
at this slice. Thus the ball lasts long enough to generate a
[positive disk](../FengWangKac/BoltzmannEntropyTimeSeedDisk.lean).
Sliding the window gives a [common core](../FengWangKac/BoltzmannEntropyTimeSeedCore.lean)
and angular spreading gives the Gaussian bound. With the sphere gap,
a cubic bound and a sufficiently high initial moment, one can then
[create polynomial Fisher information](../FengWangKac/BoltzmannFreeDataCreate.lean)
using a peak bound only on $[T/4,T]$ for $0<T\le1$.

### Common lower bounds from ordinary Fisher information

Fix a power angular law with $0<\nu<1$, an interval $[\gamma_0,-2]$
with $\gamma_0>-3$, and a bound $I>0$ for ordinary Fisher information
and $\int (1+|v|^2) f(v)\,dv$. Assume the sphere inequality for the
chosen kinetic exponent. For any $\delta>0$,
[Seed.gaussian](../FengWangKac/BoltzmannSeedFloorGaussian.lean) gives
$c,A>0$ such that every classical solution in the stated class on
$[0,T]$ satisfies
$$
u_t(v)\ge c\exp(-A|v|^2)\qquad(\delta\le t\le T).
$$
The constants are independent of $T$, of the individual initial lower
bound and of the upper and derivative constants. The estimate applies
up to the given stopping time even far inside the supercritical range.

* [Choosing a ball](../FengWangKac/BoltzmannSeedFloorChoice.lean) uses
  the velocity translation estimate from ordinary Fisher information
  and tightness from energy. The integral of $(2m-f)_+$ over a ball
  of radius $3r$ is small for some center in a bounded set.
* [Time continuity](../FengWangKac/BoltzmannSeedFloorTime.lean) keeps
  the deficit small on a common short interval. This gives a positive
  [gain from the collision integral](../FengWangKac/BoltzmannSeedFloorGain.lean).
  The [comparison](../FengWangKac/BoltzmannSeedFloorRamp.lean) uses a
  translated parabolic cap with curvature cost $1+R^{-2}$.
* [Iteration](../FengWangKac/BoltzmannSeedFloorIteration.lean) enlarges
  a ball by a factor $5/4$ at a time. [Restarting](../FengWangKac/BoltzmannSeedFloorCore.lean)
  just before any desired time gives a common lower bound on each
  compact ball. Expansion to all velocities uses radii approaching
  $\sqrt{2}$ times the previous radius.

For each $j$, [Seed.weights](../FengWangKac/BoltzmannSeedFloorWeights.lean)
also gives a common bound for weighted Fisher information of order $j$
after delay $\delta$, given one sufficiently high initial moment.

#### Uniformity for viscosity limits

[Seed.physical](../FengWangKac/BoltzmannSeedFloorLimit.lean) proves
the same lower Maxwellian for **every** $t\ge\delta$ of any viscosity
limit, almost everywhere in velocity. This includes possible singular
times. The parameters are common to all the above initial bounds and
all schemes for the same physical angular law. To see the uniformity,
[the angular estimates](../FengWangKac/BoltzmannSeedFloorAngles.lean)
use only upper bounds on the first and second angular moments and a
lower bound near right angles. Every scheme satisfies these bounds
eventually, even when its added angular law has a different singularity.

[WeightedSeed.physical](../FengWangKac/BoltzmannSeedWeightPhysical.lean)
controls $\int \langle v\rangle^{2(j+1)}|G_t(v)|^2\,dv$ for every
$t\ge\delta$, where $G_t=2\nabla\sqrt{u_t}$. It uses one high initial
moment in addition to the Fisher and energy bounds. The
[selection step](../FengWangKac/BoltzmannSeedWeightSelection.lean)
uses monotonicity of the center dissipation under addition of a
nonnegative angular component. The
[estimate on a translated interval](../FengWangKac/BoltzmannSeedWeightControl.lean)
then only needs control after a positive delay.

For each integer $j\ge0$ and energy and Fisher bound $I$, choose a
sufficiently high even moment order. Fix its initial bound and $\delta>0$.
[WeightedSeed.joint](../FengWangKac/BoltzmannSeedWeightJoint.lean)
gives a common $B$ and, for each limit, a measurable positive $H$ with

$$
\int_s^t H(r)\,dr\le B(1+t-s)\quad(\delta\le s\le t).
$$

For almost every $t>\delta$ and all $x$, **each** of

$$
\int \frac{\langle v\rangle^j|G_t(v)|^2}{|v-x|^\nu}\,dv,\qquad
\int \frac{\langle v\rangle^j u_t(v)}{|v-x|^{2+\nu}}\,dv
$$

is at most $H(t)$. The time integral bound is uniform over the class,
while $H$ can depend on the limit and the scheme. This gives neither
uniform smallness on shrinking time windows nor a larger spatial
singularity exponent. Those distinctions matter in the strictly
supercritical range.

#### A strip without common pointwise bounds

[ISV.fisher_distribution_crossing](../FengWangKac/BoltzmannFreeDataFisherChaos.lean)
uses the same $p,\alpha$, fixed equilibrium and weak distribution
bound as in the next result. Given $I$, first choose a single moment
order $2(n+6)$. For any bounds on this moment and the weak distribution
there are $d,X,M>0$ giving the global conclusions, relaxation, uniform
floor, time-uniform entropic chaos and both displayed upper estimates
below for $0<-\gamma-\nu-2\le d$. Neither a common lower bound nor a
common peak bound nor an initial weighted Fisher bound enters this
choice. Each initial datum still satisfies the individual Datum
hypotheses. The particle constants can depend on the datum.
[The weighted version](../FengWangKac/BoltzmannFreeDataChaos.lean)
uses an initial weighted Fisher bound instead of generating it after
positive time.

### A common strip without initial peak or Fisher bounds

Fix the angular law, $0<\nu<1$, a Maxwellian with temperature $\tau>0$
and mean $w$, a lower bound $c\exp(-A|v|^2)$ with $c,A>0$, and

$$
3<p<\frac{3}{1-\nu},\qquad
1-\frac{p(1-\nu)}3<\alpha<\frac{p\nu}3.
$$

[ISV.distribution_crossing](../FengWangKac/BoltzmannUniformDataChaos.lean)
gives the following order of choices. First choose a moment order $2(n+6)$.
For any weak distribution bound $W$ and moment bound $N_0$, choose a
second order $2(m+6)$. Given its bound $N_1$, there are $d,X,M>0$.
These constants work simultaneously for all admissible data and kinetic
powers with $0<\sigma=-2-\gamma-\nu\le d$, subject to the sphere
inequality, the prescribed Gaussian lower bound, the same mass, momentum
and energy as the fixed Maxwellian, and

$$
\sup_{V\ge1} V^p|\{f>V\}|\le W,\qquad
\int \langle v\rangle^{2(n+6)} f\,dv\le N_0,\qquad
\int \langle v\rangle^{2(m+6)} f\,dv\le N_1.
$$

The classical solution exists globally, relaxes to equilibrium and has
the particle estimates and time-uniform entropic chaos. It satisfies

$$
\sup_{t\ge0,V>0} V^p|\{f_t>V\}|\le X,\qquad
\|f_t\|_\infty\le\max\{M,(\alpha t/2)^{-1/\alpha}\}\quad(t>0).
$$

There is no smallness condition on initial entropy or distance to a
reference solution. No common upper Gaussian, peak, Fisher information
or derivative bound is assumed. The particle error constants may depend
on the individual datum. The width $d$ is existential and can depend on
all the fixed bounds. This does not give the full range $\sigma>0$.

#### Why the time interval can be infinite

1. [Reduction to a finite time](../FengWangKac/BoltzmannUniformCrossingReduction.lean).
   On a fixed kinetic interval with $0<\sigma\le\sigma_0<\nu$, the initial
   Fisher information, energy, one high moment and fixed invariants give
   a common time after which all sufficiently long stopped solutions have
   uniformly bounded height. The proof uses a uniform entropy production
   gap, a bounded slice in the following unit interval, and the thermal
   continuation estimate. Global existence is still needed up to that time.
2. [An inverse height estimate](../FengWangKac/BoltzmannUniformCrossingInverse.lean).
   Let $H$ be the peak and $a=\sigma/(1-\nu)$. Splitting the collision
   frequency at radius $H^{-1/(1-\nu)}$ controls it by $H^a$ times a
   constant plus $H^a$ times the Riesz potential of order $2+\nu$ at
   the maximizing velocity. The weighted Fisher estimate controls the potential’s
   time integral on the chosen finite horizon. Thus
   $H(0)^{-a}\le H(t)^{-a}+aG$ with $G$ bounded independently of the
   distance to criticality. If $H(0)\le U$, the
   [scalar comparison](../FengWangKac/BoltzmannUniformCrossingScalar.lean)
   gives $H(t)\le U\exp(2G)$ for all sufficiently small $a>0$.
   This proves [ISV.weighted_crossing](../FengWangKac/BoltzmannUniformCrossingChaos.lean)
   under common bounds on the initial peak and a polynomial Fisher weight,
   energy and one high moment, with fixed invariants.
3. [Fisher creation](../FengWangKac/BoltzmannFisherCreationEstimate.lean).
   Given a Gaussian floor and one moment on a stopped interval of length
   at most one, $t^{8/\nu} I(f_t)$ is uniformly bounded. At a positive
   maximum of this product, $tD(t)\le(16/\nu)I(f_t)$ for the center
   dissipation $D$. In the angular interpolation estimate use a radius
   $r t^{1/\nu}$ with $r$ small. The dissipation term is then absorbed
   and the remainder has the required time power. Averaging $D$ over
   the second half of the interval and propagating the resulting bound
   [creates any prescribed polynomial Fisher weight](../FengWangKac/BoltzmannFisherCreationWeighted.lean)
   away from time zero, given a sufficiently high ordinary moment.
4. [Common initial interval](../FengWangKac/BoltzmannUniformDataLifespan.lean).
   Uniform high-level damping across a kinetic interval gives the initial
   smoothing estimate. The resulting cubic bound propagates the floor
   and moments needed in step 3. Apply steps 1 and 2 starting at the
   common positive time. [Continuation of the original solution](../FengWangKac/BoltzmannUniformDataRestart.lean)
   preserves the particle problem with its original initial law.

### Fisher creation at the diffusion rate

Fix $-3<\gamma_0\le\gamma\le-2$, a power angular law of order
$0<\nu<1$, and the sphere inequality $\gamma^2\le4\Lambda$.
For each integer $j\ge0$ there is a moment order $m$ such that
[RapidFisher.initial_rate](../FengWangKac/BoltzmannRapidFisherInitial.lean)
gives the following estimate for a smooth logarithmic solution up to any
stopping time $0<T\le1$.
Assume a common Gaussian lower bound at time zero, $M_m(f_0)\le N$,
and $\int f_t^3\,dv\le B$ for $0\le t\le T$. Then
$$
 T^{2/\nu}\left(1+
    \int \langle v\rangle^{2(j+1)} f_T|\nabla\log f_T|^2\,dv\right)
 \le C_j .
$$
The constant is uniform in $\gamma$ on this range and independent of
the initial Fisher information, peak height, upper Gaussian and derivative
bounds. The order $m$ may depend on $j$. The cubic bound is available
along each regular evolution by Fisher monotonicity. For a family with
no common initial Fisher bound one needs a separate common cubic bound.

The proof uses the [translated local mass](../FengWangKac/BoltzmannRapidFisherAverage.lean)
$U_\rho(x)=\int_{|y|\le20} f(x+\rho y)\,dy$.
Its integral in $x$ is the volume of the radius-twenty ball for every
$\rho>0$. Write $Z=(1+U_\rho)^{1/4}$ and $X=\langle x\rangle$.
On an angular band of radius $\rho/X^n$, the three
[shifted logarithms](../FengWangKac/BoltzmannRapidFisherBound.lean)
can all be estimated after subtracting $4\log Z$ and using the lower
Gaussian. The resulting square error has a factor
$\rho^{-2}X^{10+8n}f Z^2$. For $Y\ge1$,
$Y f Z^2\le 2Y^4 f+f^3+U_\rho$.
Thus [weighted interpolation](../FengWangKac/BoltzmannRapidFisherWeighted.lean)
gives $I_j\le C_j\rho^\nu D_c+C_j'\rho^{-2}$ when the floor, cubic
integral and a sufficiently high moment are controlled.

At a positive maximum of $t^{2/\nu} I(f_t)$, the center dissipation
satisfies $tD_c\le(4/\nu) I(f_t)$. Choosing $\rho=r t^{1/\nu}$
with fixed small $r$ proves [unweighted creation](../FengWangKac/BoltzmannRapidFisherCreation.lean).
Averaging $D_c$ on $[T/2,T]$ and using $\rho=T^{1/\nu}/2$ gives
[a time in this interval](../FengWangKac/BoltzmannRapidFisherSlice.lean)
where $I_j\le C_j T^{-2/\nu}$.
The [weighted production estimate](../FengWangKac/BoltzmannCubicChargeProduction.lean)
keeps $\int f^3$ in the collision partner integral. This makes the
[exponential growth factor](../FengWangKac/BoltzmannRapidFisherTransfer.lean)
independent of the initial Fisher information, so the same exponent
holds [at the terminal time](../FengWangKac/BoltzmannRapidFisherTerminal.lean).

## Global weak evolution

The [approximation scheme](../FengWangKac/BoltzmannHSLmScheme.lean) adds a vanishing angular component of higher order. Moving $\gamma$ slightly toward zero keeps the spherical inequality available even at equality. Compactness gives a subsequence converging in $L^1$ at each time. The construction makes no uniqueness assertion for arbitrary weak solutions.

The [weak formulation](../FengWangKac/BoltzmannHSLmGlobal.lean) includes conservation of mass, momentum and energy, Lipschitz continuity in $L^1$ in time, a uniform cubic integral and uniform bounds on every polynomial moment. The [entropy inequality](../FengWangKac/BoltzmannHSLnGlobal.lean) applies on every subinterval. [Relaxation](../FengWangKac/BoltzmannHSLnLate.lean) holds in relative entropy and in $L^1$.

The [Fisher solution](../FengWangKac/BoltzmannHSLqGlobal.lean) has a representative with a [single Gaussian lower bound](../FengWangKac/BoltzmannCompactChaosFloor.lean) for all $t\ge0$. The constants are common to every approximating solution. The proof uses the angular mass near right-angle collisions retained from the original kernel, the uniform upper bound on the second angular moment and uniform relaxation in $L^1$. At each time the [weak derivative identities](../FengWangKac/BoltzmannHSLqSob.lean) give $G_t=2\nabla\sqrt{f_t}$ and $\nabla f_t=\sqrt{f_t}G_t$. With the [center dissipation](../FengWangKac/BoltzmannHSLqCenter.lean) denoted by $D_c$, the bound is

$$
  2\int |G_t|^2\,dv + \int_0^t D_c(f_s,G_s)\,ds
  \le 2 I(f_0).
$$

In particular the center dissipation is integrable on the full half-line. The [identification theorem](../FengWangKac/BoltzmannHSLpIdentification.lean) gives agreement almost everywhere in velocity at every time in the lifespan of a regular solution with the same datum.

For every such limit the [collision equation in $L^1$](../FengWangKac/BoltzmannHSLrStrong.lean) holds on the whole half-line. Its [time derivative](../FengWangKac/BoltzmannHSUtStrong.lean) is $Q(f_t,f_t)$ in $L^1$, with a right derivative at zero. When $0<\nu<1$ the [derivative is Hölder continuous](../FengWangKac/BoltzmannHSLsHolder.lean) of order $1-\nu$ and the [first-order remainder](../FengWangKac/BoltzmannHSLsTaylor.lean) is bounded by $C|t-s|^{2-\nu}$. This is time regularity with values in $L^1$. Spatial boundedness is a separate continuation question.

The [physical entropy production](../FengWangKac/BoltzmannHSUuProduction.lean) is finite and continuous. Writing $\mathcal H(f)=\int f\log f$ and $P=f\otimes f$, the [exact balance](../FengWangKac/BoltzmannHSUuBalance.lean) gives

$$
 \mathcal H(f_s)-\mathcal H(f_t)=\int_s^t \mathcal D(f_r)\,dr,\qquad
 \mathcal D(f)=\frac14\int W(P'-P)(\log P'-\log P)\,dv\,dw\,d\sigma .
$$

### Polynomial Fisher and cubic moments

Let $f_t$ be any viscosity limit and $G_t=2\nabla\sqrt{f_t}$ its distributional gradient field in the normalization above. For every integer $k\ge 0$, the [global weighted estimate](../FengWangKac/BoltzmannUniformScoreLimit.lean) gives
$$
 \sup_{t\ge0}\int_{\mathbb R^3}\langle v\rangle^k
       \left(|G_t(v)|^2+f_t(v)^3\right)\,dv < \infty .
$$
The supremum includes each possible singular time. The proof allows equality in the spherical criterion. The constant can depend on $k$. Both integrated tails decay faster than every power, uniformly in time. The spatial integrability exponent of $f_t$ here is still three.

For $n\ge1$ set $w(v)=(1+|v|^2)^n$, $I_w(f)=4\int w|\nabla\sqrt f|^2$. On a shell of energy $E=|v|^2+|v_*|^2$ and speed $z=|v-v_*|$, put $L=n(1+E)^n$ and
$$
 c=\max\{0,(1+E/2)^n-Lz\}.
$$
The [weight inequalities](../FengWangKac/BoltzmannPowerWeightMatrix.lean) give $d^2\le m(m-c)$ and $m-c\le 2Lz$, where $m$ and $d$ are the half-sum and half-difference of the two weights. Their [changes in a collision](../FengWangKac/BoltzmannPowerWeightChanges.lean) are at most $Lz$ times the chord between the relative directions. After [exchange and reversal](../FengWangKac/BoltzmannPowerWeightQuartet.lean) the term with coefficient $c$ has [nonpositive integral](../FengWangKac/BoltzmannPowerWeightGap.lean). One inverse power of $z$ remains in the coefficient of the squared product mismatch. The angular estimate for this mismatch supplies two powers of $z$.

Consequently the two errors have a common radial factor $Lz^{\gamma+1}$. For $z\le1$ the [partner estimate](../FengWangKac/BoltzmannPowerWeightPartners.lean) uses $(1+E)^n\le3^n w(v)$ and the unweighted cubic bound. For $z\ge1$ it uses $(1+E)^n\le w(v)w(v_*)$ and the moment of order $2n$. The [production estimate](../FengWangKac/BoltzmannPowerWeightWork.lean) and [time comparison](../FengWangKac/BoltzmannPowerWeightTime.lean) yield
$$
 1+I_w(f_t^{(j)})\le (1+I_w(f_0))e^{B_n t}
$$
with $B_n$ [independent of the approximation index](../FengWangKac/BoltzmannPowerWeightScheme.lean). Apply [Sobolev's inequality](../FengWangKac/BoltzmannPowerWeightCubic.lean) to $w\sqrt{f_t^{(j)}}$, then use Fatou's lemma and [weak lower semicontinuity](../FengWangKac/BoltzmannPowerWeightLower.lean). The latter step first truncates the multiplier, so it does not require strong convergence of the weighted gradients.

### Absorbing the weighted information

The exponential estimate alone depends on the time horizon. To obtain a constant independent of time, the [interpolation inequality](../FengWangKac/BoltzmannUniformScoreInterpolation.lean) uses only the original angular law, mass one and the [common Gaussian lower bound](../FengWangKac/BoltzmannCompactChaosFloor.lean) in the constants. For each $n\ge1$ there is a finite integer $m=m(n,\nu)$ such that for every $\epsilon>0$,
$$
 I_w(g)\le \epsilon D_c(g)+C_{\epsilon,n}\int\langle v\rangle^m g(v)\,dv .
$$
Here $g$ is a regular slice. Write $S=\nabla\log g$, $X=2\langle v\rangle$, and $d_c(v)$ for the [density of the center dissipation](../FengWangKac/BoltzmannUniformScoreFrame.lean) in the first velocity. The following [estimate at one angular scale](../FengWangKac/BoltzmannUniformScoreCoercive.lean) holds for almost every $v$ and all $0<r\le1/2$,
$$
 g(v)|S(v)|^2 \le C X^3 r^\nu d_c(v)+C X^{10}r^{-8}g(v).
$$

To see the origin of the two terms, localize the partner to a ball where the Gaussian lower bound is fixed and the kinetic factor is at least a constant times $X^{-3}$. On the angular band $(r,2r]$ test the jump $S(v)+S(v_*)-S(v')-S(v_*')$ against $S(v)$. The [three signed averages](../FengWangKac/BoltzmannUniformScoreSquare.lean) over the collision frame each have size at most $C|S(v)|X^5r^{-4}$. Indeed, [disintegration](../FengWangKac/BoltzmannUniformScoreDisintegrate.lean) puts each score at $v+\lambda y$ under a Lipschitz density supported on $|y|\le 8X$, with $r/4\le|\lambda|\le1$. [Moving the derivative](../FengWangKac/BoltzmannUniformScoreShift.lean) onto this density costs $|\lambda|^{-1}$. The negative part of the logarithm is bounded by a quadratic polynomial and the integral of its positive part costs at most $|\lambda|^{-3}$. Completing the square and using the angular mass lower bound gives the displayed estimate. Now [choose](../FengWangKac/BoltzmannUniformScoreScale.lean) $r=\rho\langle v\rangle^{-N}$ with $N\nu\ge 2n+3$ and $\rho$ small.

For a regular approximation, $D_c\le16\mathcal D_{n-1}$ with the weighted cost defined below. At a positive time of maximum on $[0,T]$ the [left comparison](../FengWangKac/BoltzmannUniformScoreMaximum.lean) gives $\mathcal D_{n-1}/4\le P(1+I_w)$ with $P$ independent of $T$ and the approximation. Choosing $\epsilon$ sufficiently small and using the uniform moments bounds this maximum. If it occurs at zero, the initial information suffices. The same comparison on subintervals yields the [translated integral estimate](../FengWangKac/BoltzmannUniformScoreIntervals.lean)
$$
 \int_s^t\mathcal D_{n-1}(y)\,dy\le C_n(1+t-s),\qquad 0\le s\le t.
$$

### Weighted inverse powers of distance

Write $D_j(t)$ for the center dissipation of approximation $\phi(j)$ and $D_*(t)=\liminf_j D_j(t)$ for $t>0$. The [time budget](../FengWangKac/BoltzmannHSEabTime.lean) is $\int_0^\infty D_*(t)\,dt\le2I(f_0)$. This quantity comes from the chosen subsequence. The estimates below do not identify it with $D_c(f_t,G_t)$.

For every integer $k\ge0$, [weighted Hardy bounds](../FengWangKac/BoltzmannWeightedRieszInverse.lean) give
$$
 \sup_{0\le t\le T}\sup_x \int \langle v\rangle^k |v-x|^{-2}f_t(v)\,dv<\infty
$$
for both the approximations and the limit. For $0<\delta<\nu<1$, [WeightedPotentials.joint](../FengWangKac/BoltzmannWeightedRieszBudget.lean) gives, for almost every $t\in(0,T]$ and all centers $x$ simultaneously,
$$
 \int \frac{\langle v\rangle^k}{|v-x|^\delta}
 \left(\frac{f_t(v)}{|v-x|^2}+|G_t(v)|^2\right)dv
 \le C_{k,T,\delta}(2+D_*(t))^{\delta/\nu}.
$$
In particular, the same majorant works for all centers and belongs to [strong $L^{\nu/\delta}$ in time](../FengWangKac/BoltzmannWeightedRieszTime.lean). To remove the factor $\langle x\rangle^{22}$ in the [endpoint estimate](../FengWangKac/BoltzmannHSEaaRiesz.lean), choose $m(1-\delta/\nu)\ge k+22$. [Split the integral](../FengWangKac/BoltzmannWeightedRieszSplit.lean) according as $|v-x|^{-\nu}/(2+D_*)$ is at most $\langle v\rangle^m$ or larger. The first region uses the weighted Hardy and Fisher bounds of order $k+m$. In the second, $\langle x\rangle\le2\langle v\rangle$ and the extra power absorbs the center dependence.

### The weighted endpoint

At $\delta=\nu$ the interpolation exponent above vanishes. A separate argument gives the [endpoint estimate](../FengWangKac/BoltzmannWeightedEndpointLimit.lean). For each integer $k\ge0$ there is a [single positive measurable function](../FengWangKac/BoltzmannUniformScoreJoint.lean) $H_k$ with $\int_s^t H_k(y)\,dy\le C_k(1+t-s)$ for $0\le s\le t$ such that for almost every $t>0$ and every $x\in\mathbb R^3$,
$$
 \int \frac{\langle v\rangle^k}{|v-x|^\nu}
 \left(\frac{f_t(v)}{|v-x|^2}+|G_t(v)|^2\right)\,dv
 \le 2H_k(t).
$$
Each of the two integrals is at most $H_k(t)$. This result uses $0<\nu<1$ and permits $\gamma^2=4\Lambda$.

1. Put $p=(v,w)$, $q=(v',w')$, $S_v=\nabla\log f(v)$ and $P(p)=S_v+S_w$. Write $\Delta$ for the incoming value minus the outgoing one. At order $j$ let $a(v)=\langle v\rangle^{2(j+1)}$ and let $h$ be the [common shell weight](../FengWangKac/BoltzmannPowerWeightMatrix.lean). The [four-event inequality](../FengWangKac/BoltzmannWeightedDissQuartet.lean) retains the nonnegative cost
   $$
    f(v)f(w)\left(\frac h2|\Delta P|^2+
       \frac{a(v')-h}{4}|S_v-S_{v'}|^2\right).
   $$
   Its collision integral $\mathcal D_j$ controls the [unweighted translation loss](../FengWangKac/BoltzmannWeightedDissCenter.lean) by $D_c\le16\mathcal D_j$. Its [time integral on finite intervals](../FengWangKac/BoltzmannWeightedDissScheme.lean) is bounded independently of the regularization.
2. The [reference gradient](../FengWangKac/BoltzmannWeightedCapChoice.lean) is $P(q)$ if $a(v')\le2h$ and $S_{v'}$ otherwise. This choice is fixed during angular integration by parts. The [cap estimate](../FengWangKac/BoltzmannWeightedCapAngular.lean) gains a factor $(2/\langle x\rangle)^{2(j+1)}$ in front of the cost when the corresponding velocity patch is small enough. [Summing the angular windows](../FengWangKac/BoltzmannWeightedCapWindows.lean) charges the full cost only once.
3. Take $j=k+21$. A [dilation](../FengWangKac/BoltzmannWeightedCapRadii.lean) by $\langle x\rangle^{k+33}$ balances the losses of orders $11$ and $22$. For a starting radius $s=(A\langle x\rangle^L)^{-1}$, the [dyadic Fisher bound](../FengWangKac/BoltzmannWeightedCapStacks.lean) is
   $$
   \langle x\rangle^k\sum_{i=0}^{n-1}r_i^{-\nu}
   \int_{|v-x|\le r_i} f(v)|S_v|^2\,dv\le C(1+\mathcal D_j),
   \qquad r_i=2^{-i}s .
   $$
   The [localized Hardy inequality](../FengWangKac/BoltzmannWeightedCapHardy.lean) transfers this bound to the density. The derivative of the cutoff contributes only on $1\le |v-x|\le2$. Polynomial moments control this term and the initial radius. This proves the [uniform estimate on regular slices](../FengWangKac/BoltzmannWeightedCapEndpoint.lean).
4. The [measurable lower limit](../FengWangKac/BoltzmannWeightedDissBudget.lean) of the weighted costs is finite almost everywhere. [Lower semicontinuity](../FengWangKac/BoltzmannWeightedEndpointLower.lean) along a subsequence of bounded cost gives both estimates at each such time.

### A weighted moment of the logarithmic gradient

Write $G=2\nabla\sqrt{u}$ for the canonical weak gradient and $S=G/\sqrt{u}$ on the set where $u>0$. This set has full velocity measure at each nonnegative time. For $0<\nu\le1$ and every integer $k\ge0$, [ScorePower.time](../FengWangKac/BoltzmannScorePowerTime.lean) proves

$$
 \int_s^t\!\int_{\mathbb R^3}\langle v\rangle^k u_\tau(v)|S_\tau(v)|^{2+\nu}\,dv\,d\tau
 \le C_k(1+t-s),\qquad 0\le s\le t.
$$

The estimate holds for every viscosity limit under the power-angle assumptions, including the strictly supercritical range. The constant is independent of the starting time. The proof uses the existing Gaussian lower bound, the uniform polynomial moments and weighted Fisher information, and the interval estimates for weighted Fisher dissipation. No regularity of the time interval is assumed.

**The short arc.** On a smooth approximating slice $f$, write $S=\nabla\log f$, $Z=|S(x)|$, $X=\langle x\rangle$ and $F(x)=X^k f(x) Z^{2+\nu}$. Fix a large number $T$ depending only on $k$. For $Z\le32TX$ the weighted Fisher estimates suffice. Otherwise put $r=T/Z$. The [orientation estimate](../FengWangKac/BoltzmannScorePowerOrientation.lean) selects a set of collision parameters of measure at least $\pi/3$ on which the partner $w$ satisfies $|w|\le4$ and the initial tangent of the relative velocity has scalar product at least $Z$ with $S(x)$. This follows by taking a unit ball of partners and averaging over four tangent directions.

Write $x_\theta=x+\delta_\theta$, $w_\theta=w-\delta_\theta$ along such an arc. Since $rX\le1/32$, $|\delta_\theta|\le1$ for $0\le\theta\le r$. Integrating the derivative of $\log f(x_\theta)$ gives the [alternative](../FengWangKac/BoltzmannScorePowerGrowth.lean)

$$
 rZ^2\le1024X^2\int_0^r |S(x)-S(x_\theta)|^2\,d\theta
 \quad\text{or}\quad
 f(x)\le e^{-T/32} f(x_\theta)\quad(r/2<\theta\le r).
$$

In the latter case, if $|S(x_\theta)|$ lies outside $[Z/2,2Z]$, then $Z^2\le4|S(x)-S(x_\theta)|^2$. In the remaining case the [comparison at the two ends](../FengWangKac/BoltzmannScorePowerCompare.lean) transfers the integrand to $x_\theta$. For a velocity $y$ distribute $F(y)$ uniformly over $0<\theta\le2T/|S(y)|$, assigning zero when $S(y)=0$. The displacement is independent of $x$ at fixed angle and relative velocity. Thus translation and Fubini [bound the transferred integral](../FengWangKac/BoltzmannScorePowerAggregate.lean) by $|B_5|\int F$, before multiplication by the exponentially small coefficient. This argument accounts for the variation of the integration interval with the score.

**The difference term.** The [two retained squares](../FengWangKac/BoltzmannScorePowerSplit.lean) control the first particle's score difference up to the scores of $w$ and $w_\theta$. The [partner terms](../FengWangKac/BoltzmannScorePowerPartners.lean) cost at most $9rI(f)$ after weighting by their densities and integrating the angle and relative velocity. Here $\cos(\theta/2)^{-3}\le8$ controls the second change of variables. The Gaussian floor applies on the entire partner ball. The weight of index $k+5$ also pays for the kinetic factor because $-3<\gamma\le-2$. The angular density is at least $l r^{-1-\nu}$ on $(0,r]$. The [scale cancellation](../FengWangKac/BoltzmannScorePowerScale.lean) is exact since $Z^\nu r^\nu=T^\nu$. Choosing $T$ large enough absorbs the transferred term and gives the [static inequality](../FengWangKac/BoltzmannScorePowerStatic.lean).

**Passage to the limit.** At a fixed time let $f_i\to u$ almost everywhere and $G_i=2\nabla\sqrt{f_i}\rightharpoonup G$ in $L^2$. Put $a=|S|$, $b_i=|\nabla\log f_i|$ and truncate $W=\langle v\rangle^k a^\nu$ by $W_N=W\mathbf1_{\{W\le N\}}$. The multipliers $\sqrt{W_N\min(u,f_i)/f_i}$ are bounded and converge almost everywhere to $\sqrt{W_N}$. Use the [supporting inequality](../FengWangKac/BoltzmannScorePowerYoung.lean)

$$
 (2+\nu)a^\nu b_i^2\le 2b_i^{2+\nu}+\nu a^{2+\nu}.
$$

Weak lower semicontinuity for the multiplied gradients bounds $(2+\nu)\int W_N |G|^2$ by twice the lower limit of the score moments plus $\nu\int W_N |G|^2$. [Cancellation and removal of the truncation](../FengWangKac/BoltzmannScorePowerLower.lean) preserve the constant. Apply this on the slices with finite lower dissipation cost, then integrate in time.

### The Sobolev endpoint for the physical density

For $0<\nu<1$, let $p=2+\nu$ and $q=3/(1-\nu)$. For each nonnegative integer $k$, [ScoreSobolev.time](../FengWangKac/BoltzmannScoreSobolevTime.lean) proves that $\langle v\rangle^k u_t$ is in strong $L^q_v$ at almost every positive time, with

$$
 \int_s^t \|\langle v\rangle^k u_\tau\|_{L^q_v}\,d\tau
 \le C_k(1+t-s),\qquad 0\le s\le t.
$$

Indeed $(pq)^{-1}=p^{-1}-1/3$. Apply the [three-dimensional Sobolev inequality](../FengWangKac/BoltzmannScoreSobolevCompact.lean) to compact truncations of $g=\langle v\rangle^{2(k+1)} f^{1/p}$ on an approximating slice. The [derivative estimate](../FengWangKac/BoltzmannScoreSobolevEnergy.lean) bounds the $p$-th power of the gradient by a constant times $\langle v\rangle^{6(k+1)} f(1+|\nabla\log f|^p)$, uniformly in the truncation radius. Since $g^p\ge\langle v\rangle^k f$, [removing the truncation](../FengWangKac/BoltzmannScoreSobolevBound.lean) gives a bound linear in the weighted moment and the score integral. [Passing to the physical slice](../FengWangKac/BoltzmannScoreSobolevLimit.lean) along indices of bounded dissipation cost gives the stated spatial exponent, with the time bound inherited from the dissipation estimate.

When $\sigma=-2-\gamma-\nu>0$, the kinetic potential has order $-\gamma=2+\nu+\sigma$. The new spatial norm gives the ball mass exponent $2+\nu$. The remaining difference $\sigma$ matters for continuation and for the time-integrated comparison in the chaos estimates.

### Strong mixed density estimates beyond the cubic

Let $0<\nu<1$ and $p=1+2/(1-\nu)$. For every nonnegative integer $j$, [DensityGain.intervals](../FengWangKac/BoltzmannDensityGainExponent.lean) proves that $\langle v\rangle^j u_t$ belongs to $L^p_v$ for almost every $t>0$, and for all $0\le s\le t$,

$$
  \int_s^t \|\langle v\rangle^j u_\tau\|_{L^p_v}^{p/(p-1)}\,d\tau
  \le C_j(1+t-s).
$$

The exponent is strictly larger than three in velocity. Both norms are strong. The constant is uniform in the starting time and the estimate holds across possible singular times.

**Proof.** For a nonnegative $C^1$ function $g$, suppose that $\int g^2\le B$, $\int|\nabla g|^2\le I$ and $\int_{B_r(x)}g^2\le H r^{2+\nu}$ for every center and radius. Write $\kappa=1/(1-\nu)$. Take $M_i=4^i$ for $i\ge0$ and $g_i=M_i\chi(g/M_i)$ where $\chi$ is a smooth transition from zero to one on $[1,2]$ with slope bounded by $K$. The [gradient supports](../FengWangKac/BoltzmannDensityGainEnergy.lean) give $\sum_i\int|\nabla g_i|^2\le K^2 I$. At $r_i=(4H/M_i^2)^\kappa$ the average of $g_i^2$ over every ball of radius $r_i$ is at most $M_i^2/4$. The [translation estimate](../FengWangKac/BoltzmannDensityGainScale.lean) then yields

$$
 (M_i^2)^{2\kappa}\int (g_i^2-M_i^2/2)_+
 \le 2(4H)^{2\kappa}\int |\nabla g_i|^2.
$$

[Summing the levels](../FengWangKac/BoltzmannDensityGainPower.lean) gives $\int (g^2)^p\le64^p(B+4(4H)^{2\kappa}K^2 I)$. Apply this to $g=\langle v\rangle^{2(j+1)}\sqrt{f}$ on each [regularized slice](../FengWangKac/BoltzmannDensityGainScheme.lean). Weighted moments and Fisher information bound $B,I$ uniformly. The endpoint potential bounds $H$ by a constant times one plus the weighted dissipation. [Passing to the limit at finite cost](../FengWangKac/BoltzmannDensityGainLimit.lean) and [integrating the resulting power](../FengWangKac/BoltzmannDensityGainMixed.lean) give the claim.

To compare with the [mixed regularity criterion](#the-intermediate-mixed-endpoint), write $\sigma=-2-\gamma-\nu>0$. When $p$ lies in the range of that criterion, it requires a weak time bound of exponent $p/q$ with $q=p-1-p\sigma/\nu$. For $q>0$ this exceeds $p/(p-1)$. At $q=0$ the criterion instead tests a fixed spatial distribution threshold. The strong norm proved here alone does not settle strict supercritical regularity.

### Time regularity of the weak solution

Put $p_*=3/(-1-\gamma)$. When $\sigma\ge0$, the evolution is [continuously differentiable in $L^p$](../FengWangKac/BoltzmannHSUajRegularity.lean) for $1\le p<p_*$. The derivative is the physical collision operator. At $p_*$ the [global Lipschitz estimate](../FengWangKac/BoltzmannHSUakLipschitz.lean) holds for $\sigma>0$. The [temporal Fisher integral](../FengWangKac/BoltzmannHSUafTemporal.lean) controls the [Hellinger distance](../FengWangKac/BoltzmannHSUagHellinger.lean) between two time slices.

## Eventual regularity for all supercritical powers

Let $\sigma\ge0$. Every viscosity limit has a [compact exceptional set](../FengWangKac/BoltzmannTailRegularityLate.lean) $E\subset(0,\infty)$ of times where local essential boundedness fails. There is a finite $T>0$ such that the density is uniformly bounded on $[T,\infty)$ in all velocities. This conclusion holds even for $\sigma>\nu$, where the nullity of $E$ remains open.

**One observation time.** Put $\kappa=-(\gamma+\nu)$. Fix $\tau>0$, $m>\kappa$ and $K\ge1$. For all sufficiently small $a>0$ there are $d,M>0$ such that for any $s\ge\tau$ the [single-slice condition](../FengWangKac/BoltzmannTailRegularityRadius.lean)
$$
 \sup_x\int \psi_r(v-x) f_s(v)\,dv\le K r^m\qquad(a\le r\le1)
$$
implies $\|f_t\|_\infty\le M$ for $|t-s|\le d$. Here $\psi_r$ is the [cap probe](../FengWangKac/BoltzmannCapMassProbe.lean). The constants can depend on $a$ and the trajectory. There is no assumption on scales below $a$.

The truncated critical potential is bounded by summing over radii above $a$. The positive gap $m-\kappa$ and high ordinary moments give the required [small weighted mass](../FengWangKac/BoltzmannTailRegularityCutoff.lean) at radius $a$. The [backward estimate](../FengWangKac/BoltzmannTailRegularityWindow.lean) uses $s\ge\tau$ to fix a common time factor. The [iteration to smaller radii](../FengWangKac/BoltzmannTailRegularityGain.lean) produces growth of order $j$ with $-\gamma<j<3$ on a left interval. This bounds the full loss potential there. [Uniform smoothing](../FengWangKac/BoltzmannTailRegularitySmoothing.lean) and forward propagation give the two-sided assertion.

**Stability and relaxation.** If $g$ is a density with growth constant $K$ at all radii up to one and $\|f_s-g\|_1\le a^m$, the same condition holds with $K+1$. In particular, each [singular slice is separated in $L^1$](../FengWangKac/BoltzmannTailRegularityStability.lean) from probability densities with a prescribed common essential bound. Apply the criterion to the Maxwellian $\mathcal M$ and use [relaxation in $L^1$](../FengWangKac/BoltzmannHSLnLate.lean). Together with the initial regular interval and closedness this gives compactness.

For a possibly larger $T$, [one Hölder exponent $\alpha>\nu$ and one constant](../FengWangKac/BoltzmannTailRegularityPointwise.lean) work on the entire half-line $[T,\infty)$ in the [pointwise equation and modulus estimates](#velocity-regularity-on-bounded-strips). The representative $g_t$ given by cone averages satisfies
$$
 \lim_{t\to\infty}\left(\sup_v|g_t(v)-\mathcal M(v)|
       +\sup_v|Q(g_t,g_t)(v)|\right)=0 .
$$
For the density, [average over a fixed small ball](../FengWangKac/BoltzmannTailRegularityUniform.lean) and use the common modulus. For the collision integral, [compare to a short forward difference](../FengWangKac/BoltzmannTailRegularityRelaxation.lean) and apply the uniform temporal Hölder estimate for the derivative.

### Smooth convergence on closed sets of regular times

Write $E$ for the exceptional set and $f^{(i)}$ for the smooth approximations. The convergence of any defining subsequence to its limit $f$ is [uniform in $L^1$ over all $t\ge0$](../FengWangKac/BoltzmannFullRangeDistance.lean). On bounded time intervals this follows from the common time modulus. For the tail use uniform relaxation in relative entropy and Pinsker's inequality.

For every $\sigma\ge0$ the positive representative of $f$ is [jointly smooth and solves the pointwise equation](../FengWangKac/BoltzmannFullRangeClassical.lean) on $\big((0,\infty)\setminus E\big)\times\mathbb R^3$. On the second endpoint $\gamma+2\nu=-2$ this yields [one open set of full measure for all orders](../FengWangKac/BoltzmannFullRangeSolution.lean). For every closed $J\subset\mathbb R$ contained in $(0,\infty)\setminus E$, the defining subsequence satisfies
$$
\sup_{t\in J,v\in\mathbb R^3}\langle v\rangle^k
\left|\partial_v^\alpha\partial_t^m(f^{(i)}_t-f_t)(v)\right|\longrightarrow0,
\qquad m=0,1.
$$
Here $k$ and the multi-index $\alpha$ are arbitrary. The [closed-set theorem](../FengWangKac/BoltzmannFullRangeConvergence.lean) allows $J=[T,\infty)$ for all sufficiently large $T$. The convergence of $f^{(i)}$ concerns the viscosity construction. The limit of the particle marginals is a separate question.

**A bound independent of the approximation.** Both kinetic and angular powers may change along the approximating sequence. Write the angular laws as $b_i=b+\varepsilon_i b_{\rm add}$. For all large $i$, [decompose](../FengWangKac/BoltzmannApproxCapsMixture.lean)
$$
b_i=(1-\theta_i)b+\theta_i b_0,\qquad
\theta_i=\varepsilon_i/\varepsilon_0\le\tfrac12.
$$
Fix $-\gamma<j<3$. Use the same comparison exponent $-\gamma$ for both laws, paying at most one unit of mass in the [exterior estimate](../FengWangKac/BoltzmannApproxCapsCosts.lean). Their [radius exponents](../FengWangKac/BoltzmannApproxCapsParameters.lean) agree. The additional component has nonpositive drift at contact, leaving [at least half the damping](../FengWangKac/BoltzmannApproxCapsDecay.lean) of the original law. The resulting [iteration](../FengWangKac/BoltzmannApproxCapsIteration.lean) gives growth $O(r^j)$ down to zero and bounds the [collision frequency](../FengWangKac/BoltzmannApproxCapsLoss.lean).

More precisely, fix a delay $d>0$ and a height $K\ge0$. If at every time in $[t-d,t]$ the approximation is sufficiently close in $L^1$ to some probability density bounded by $K$, then its [height at $t$](../FengWangKac/BoltzmannApproxHeightWindow.lean) is bounded independently of $i$ and $t$. The comparison density may depend on time. Under a frequency bound, a [large maximum $M$](../FengWangKac/BoltzmannApproxHeightDamping.lean) has collision term at most $-M^{1+\nu/5}$. The [waiting time](../FengWangKac/BoltzmannApproxHeightDelay.lean) is independent of the initial maximum. In particular [singular times coincide with local blowup of the approximation heights](../FengWangKac/BoltzmannApproxHeightCompact.lean).

**Relaxation in Schwartz space.** The common Gaussian lower bound and the [interior derivative estimates on translated strips](../FengWangKac/BoltzmannUniformInteriorStrip.lean) control every weighted spatial order uniformly on a late half-line. Interpolation upgrades uniform convergence in velocity to [all spatial seminorms](../FengWangKac/BoltzmannFullRangeThermal.lean). The equation gives bounded higher time derivatives there. A uniform Taylor estimate then gives [decay in every mixed order](../FengWangKac/BoltzmannFullRangeLayers.lean)
$$
\lim_{t\to\infty}\sup_{v\in\mathbb R^3}\langle v\rangle^k
\left|\partial_v^\alpha\partial_t^m(f_t-\mathcal M)(v)\right|=0,
\qquad k,m\in\mathbb N.
$$

### Finite intervals for the pair test

Let $\sigma>0$. The [right-sided test](../FengWangKac/BoltzmannRenewalNeighborhood.lean) is equivalent to uniform entropic chaos and uniform convergence of each fixed marginal in $L^1$. It asks for narrow convergence of the pair marginal to $f_t\otimes f_t$ for almost every time in some right interval of each $s\in E$. Indeed, any first loss occurs at a singular time with entropy chaos still valid at that instant. The [open-interval pair criterion](../FengWangKac/BoltzmannWindowWeak.lean) would extend the conclusion strictly beyond it.

By compactness it suffices to test a [finite union of open intervals](../FengWangKac/BoltzmannRenewalFiniteTest.lean) centered at points of $E$. The intervals can be chosen before testing convergence. Their radii can be arbitrarily small and the measure of the union can be arbitrarily close to $|E|$. In particular when $0<\sigma\le\nu$ the union can have arbitrarily small measure. This is an equivalence. It leaves the pair convergence on those intervals to be proved.

### Discrete pair tests

Let $E$ be the compact singular set and $Z$ the given sequence of Kac laws. Write $P(t)$ for narrow convergence of the two-label law at the fixed time $t$ to $f_t\otimes f_t$. For every $\sigma>0$ the [right sample criterion](../FengWangKac/BoltzmannSamplingCriterion.lean) gives the equivalence

$$
 \text{uniform entropic chaos}
 \quad\Longleftrightarrow\quad
 \forall s\in E,\ \forall\delta>0,\ \exists t\in(s,s+\delta]\quad P(t).
$$

In particular failure would force a whole right interval on which $P(t)$ fails at every time. To prove the criterion, [identify the two-label density](../FengWangKac/BoltzmannSamplingPair.lean) of any limiting hierarchy at each sample. Consistency gives its one-label density. These two moments force the directing measure to be a point mass, so the [comparison argument](../FengWangKac/BoltzmannSamplingPropagate.lean) transports the identity on compact regular intervals. At a singular time equality follows from [right limits of mollified tests](../FengWangKac/BoltzmannSamplingTrace.lean). For any later regular time the [last preceding singular time](../FengWangKac/BoltzmannSamplingAfter.lean) has samples inside the intervening regular interval.

In the [discrete formulation](../FengWangKac/BoltzmannSamplingDiscrete.lean), put $r_n=1/(n+1)$. At each scale fix a finite set $F_n$ of positive times. Every $s\in E$ must have a sample in $(s,s+7r_n]$, and every sample must belong to one such interval. The sets may be chosen from any prescribed dense subset of the positive half-line. Uniform entropic chaos is equivalent to $P(t)$ holding for all $t\in F_n$ for infinitely many $n$. The particle limit is taken with the scale fixed. For $0<\sigma\le\nu$ the [sample sets](../FengWangKac/BoltzmannSharpGapRegular.lean) can consist entirely of regular times and satisfy $r_n^{\sigma/\nu}\# F_n\to0$. Convergence at the selected times remains to be proved.

## The exceptional set

For $0<\sigma\le\nu$, [WeightedEndpoint.from_datum](../FengWangKac/BoltzmannWeightedEndpointAlternative.lean) gives a global Fisher solution with a **closed null set** of positive times at which local essential boundedness fails. On every compact subset of its positive-time complement one essential bound works on the whole velocity space. The same solution satisfies the particle conclusions through the first possible loss of classical regularity.

At $\sigma=\nu$, the identity $2+\nu=-(\gamma+\nu)$ allows the [weighted endpoint bound](#the-weighted-endpoint) to be used directly in the [single-slice criterion](../FengWangKac/BoltzmannSuperlevelTrace.lean). This proves [nullity](../FengWangKac/BoltzmannWeightedEndpointRegular.lean) without an estimate on the Hausdorff dimension below one. At every exceptional time $s$ and each admissible integer $n$, the [weighted dissipation of order $n+22$](../FengWangKac/BoltzmannWeightedEndpointEscape.lean) tends to infinity as the approximation index tends to infinity and $t\to s$ jointly. This mechanism allows a null set of singular times.

Suppose $0<\sigma<\nu$, or equivalently $\gamma+\nu<-2<\gamma+2\nu$. For the solution constructed by [global_regular_parts](../FengWangKac/BoltzmannHSUrRegularity.lean), the times of failure of local essential boundedness form a compact null set $E\subset(0,\infty)$ with

$$
  \dim_{\rm H} E \le \frac{\sigma}{\nu}.
$$

On the complement at positive times the solution is jointly smooth and satisfies the equation pointwise. The construction uses [interior estimates of every order](../FengWangKac/BoltzmannHSEwInterior.lean) and gives convergence of the approximating solutions and collision operators in weighted spatial seminorms on compact regular time sets. The [first singular time](../FengWangKac/BoltzmannHSUpInterval.lean), if it exists, is independent of the chosen approximation.

The earlier [time integral estimate](../FengWangKac/BoltzmannHSUsLimit.lean) controls $\int_0^T\|f_t\|_\infty^p\,dt$ for every $0<p<(\nu-\sigma)/(1-\sigma)$. The [continuation criterion](../FengWangKac/BoltzmannHSLpCriterion.lean) for general viscosity limits requires $p=-2-\gamma=\nu+\sigma$ on each finite interval. Even the [endpoint estimate](#endpoint-peak-estimates-and-singular-intervals) below falls short of this exponent. A finite lifespan would force [a lower bound on the peak](../FengWangKac/BoltzmannHSUpBlowup.lean) of order $(T_*-t)^{-1/(-2-\gamma)}$. In the intermediate range it also forces the [one-sided Fisher information bound](../FengWangKac/BoltzmannHSUpTrace.lean)

$$
  \lim_{r\downarrow0}\frac{I(f_{T_*-r})-I(f_{T_*-})}{r^\alpha}
  =+\infty \qquad \text{for every }\alpha>\sigma/\nu.
$$

Here $I(f_{T_*-})$ denotes the left limit of the information along the classical branch.

At $\sigma=\nu$, [EndpointStrip.common_regular_set](../FengWangKac/BoltzmannEndpointStripGlobal.lean) gives **one open set of full measure for all velocities**. At every regular time $a$ the same representative $g$ satisfies
$$
 \partial_t g(a,v)=Q(g_a,g_a)(v)\qquad\text{for every }v\in\mathbb R^3
$$
with an absolutely convergent collision integral. On a [time interval about $a$](../FengWangKac/BoltzmannEndpointStripEquation.lean) independent of the velocity radius, $g$ is positive, locally $1/2$-Hölder in velocity and continuously differentiable in time. The spatial Hölder constants and the positive lower bounds can depend on the velocity ball. The global upper bound is uniform on compact regular time sets.

The [first step](../FengWangKac/BoltzmannEndpointStripBase.lean) converts the essential bound into a uniform ball growth estimate for every power below three. The [iteration](../FengWangKac/BoltzmannEndpointStripHolder.lean) reserves the same waiting time for each velocity radius. This strengthens the [earlier local result](../FengWangKac/BoltzmannHSEcjClassical.lean), which allowed the exceptional times to depend on the velocity ball. The proof gives no pointwise equation at a singular time.

### Logarithmic covers of the singular times

Put $\sigma=-2-\gamma-\nu>0$ and $r_i=2^{-i}$. The following estimates
hold under the original very soft assumptions on any viscosity limit.

**A simultaneous endpoint bound.** For any $m>0$,
[ScaleSum.time](../FengWangKac/BoltzmannScaleSumTime.lean) gives
$$
 \sum_{i\ge0}\int_s^t r_i^{-2-\nu}
    \sup_x\left(\langle x\rangle^m\int_{\overline B(x,r_i)}u_a(v)\,dv\right)da
 \le C_m(1+t-s),\qquad 0\le s\le t .
$$
This permits independent choices of center at every time and every scale.
Take $2+\nu<2p<3$. On a regularized slice $f$, localize the Hardy field
$(v-x_i)(r_i^2+|v-x_i|^2)^{-p}$ by a cutoff on the ball of radius two,
equal to one on the unit ball. Multiply by
$\langle x_i\rangle^m r_i^{2p-2-\nu}$.
The [differentiated cutoff](../FengWangKac/BoltzmannScaleSumLocal.lean)
costs a geometric series times an ordinary moment.
Writing $z=|\nabla\log f|$, after absorbing part of the divergence the
[scale error](../FengWangKac/BoltzmannScaleSumBand.lean) is bounded by a
constant times
$$
 \langle v\rangle^k f(v)\,z
 \min\{r_i^{-1-\nu}, z^{2p-1} r_i^{2p-2-\nu}\},\qquad k\ge m .
$$
Splitting at $r_i z=1$ gives the [weighted score cost](../FengWangKac/BoltzmannScaleSumStatic.lean)
of order $2+\nu$. Pass to the physical slice for any fixed finite
family by [lower semicontinuity](../FengWangKac/BoltzmannScaleSumLimit.lean),
then select the centers independently before integrating in time.

**The covering estimate.** For any decreasing positive sequence $w_i$
with $\sum_i w_i=\infty$, any $n$ and any $\varepsilon>0$,
[TimeContent.fine](../FengWangKac/BoltzmannTimeContentFine.lean) gives a finite
cover of the singular set by intervals of radii $2r_i^\nu$, $i\ge n$,
with
$$
 \sum_{\text{intervals}} r_i^\sigma/w_i<\varepsilon .
$$
Indices can repeat. In particular [choosing $w_i=1/(i+1)$](../FengWangKac/BoltzmannTimeContentLogarithmic.lean)
gives the logarithmic gauge $h^{\sigma/\nu}(1+|\log h|)$ for small lengths
$h$. The improvement over the power gauge is relevant when $0<\sigma\le\nu$,
including $\sigma=\nu$. For $\sigma>\nu$ this gauge alone cannot even rule
out an interval of singular times.

Indeed suppose a finite time measure satisfies
$w_i\mu([x,x+H r_i^\nu))\le C r_i^\sigma$ for all $x,i$.
By [Fubini](../FengWangKac/BoltzmannScaleSumObserved.lean), the endpoint
estimate makes $\sum_i w_i b_i(T,H)$ finite for $\mu$-almost every
positive $T$, using the [nested integrals](#summability-on-nested-time-intervals).
At any singular time the partial sums of $b_i$ eventually dominate a
positive multiple of the number of scales. [Summation by parts](../FengWangKac/BoltzmannScaleSumDiscount.lean)
would give a divergent weighted series. Thus
[the measure vanishes on the singular set](../FengWangKac/BoltzmannScaleSumSingular.lean).
For the converse covering argument take the infimum of covering costs
for the portion of the compact singular set up to time $x$.
The [Stieltjes measure](../FengWangKac/BoltzmannTimeContentSupport.lean) of
the right limits is supported on the singular set. Extending a cover by
one interval bounds the increment by the cost of that interval. Taking
$H=r_n^\nu$ and shifting the weights by $n$ therefore makes this measure
zero. Its total mass equals the infimum for the full set, giving the
[finite covers](../FengWangKac/BoltzmannTimeContentCompact.lean).
Such covers do not imply emptiness of the singular set.

### Endpoint peak estimates and singular intervals

For $\sigma>0$ write $k=(1-\sigma)^{-1}$, $p=\sigma k$, $q=\nu k$ and $M(t)=\|f_t\|_\infty$. The [peak estimate](../FengWangKac/BoltzmannSharpPeakSmall.lean) on each regularized path $f^n$, at any maximum $v$ of height $M_n$, is

$$
 \partial_t f^n_t(v)\le C(1+D_n(t))M_n^{1+p}-M_n^{1+q}.
$$

Here $D_n$ is one fixed polynomially weighted dissipation with uniformly bounded integrals over all intervals of length one. There is no loss in either exponent. Split the loss integral at $M_n^{-k}$ and use $1-k(3+\gamma)=q$. In the angular damping term take the [smaller band scale](../FengWangKac/BoltzmannSharpPeakBand.lean) $r=M_n^{-k}/(U\langle v\rangle^j)$ with $j\nu\ge3$ and $U$ large. The angular mass compensates for $\langle v\rangle^{-3}$ in the damping. If the return mass in the band is too large for the damping estimate, the endpoint potential with weight $\langle w\rangle^{3j}$ gives [direct control](../FengWangKac/BoltzmannSharpPeakReturn.lean) of $M_n^{q-p}$ by $C(1+D_n)$. A uniform lower bound at velocity zero takes care of maxima below one.

The [two-time comparison](../FengWangKac/BoltzmannSharpPeakIntervals.lean) gives

$$
 M_n(s)^{-p}+\frac p2\int_s^t M_n(r)^{q-p}\,dr
 \le M_n(t)^{-p}+C'\int_s^t (1+D_n(r))\,dr .
$$

At every positive time $M_n^{-p}$ [converges along the selected sequence](../FengWangKac/BoltzmannSharpPeakSingular.lean) to $Y=M^{-p}$, with value zero on $E$. Take a [common pointwise limit of the primitives](../FengWangKac/BoltzmannSharpPeakPrimitive.lean) on the right along a finer filter. The resulting increasing function $J$ has uniformly bounded unit increments and $Y(s)\le Y(t)+J(t)-J(s)$. Hence $Y$ has [uniformly bounded variation](../FengWangKac/BoltzmannSharpPeakVariation.lean) on unit intervals for all $\sigma>0$.

Suppose $0<\sigma<\nu$. The [endpoint integral](../FengWangKac/BoltzmannSharpPeakEndpoint.lean) of $M^{q-p}$ is bounded uniformly on unit intervals. Put $\theta=p/q=\sigma/\nu$ and $d=(1-\theta)/\theta$. The [packing bound](../FengWangKac/BoltzmannSharpGapPacking.lean) gives, for every $\varepsilon>0$, some $\delta>0$ such that

$$
 \sum_i (t_i-s_i)^\theta \le \varepsilon
$$

for every finite disjoint family $(s_i,t_i]\subset(0,\infty)$ with $t_i\in E$ and $t_i-s_i\le\delta$. Indeed, for $t\in E$, $a>0$ and $h=t-s$, either $h^\theta\le a(J(t)-J(s))$ or $M^{q-p}=Y^{-d}\ge a^d h^{\theta-1}$ almost everywhere on $(s,t)$. Choose $a$ small on a fixed compact time range containing $E$. Then choose a high level $N$ so that the integral of $(M^{q-p}-N)_+$ is small compared with $a^d\varepsilon$. For sufficiently small $h$ this excess controls $a^dh^\theta/2$ in the second case. [Adding the two bounds](../FengWangKac/BoltzmannSharpGapCombine.lean) proves the claim.

In particular the [critical Hausdorff measure](../FengWangKac/BoltzmannSharpGapHausdorff.lean) $\mathcal H^{\sigma/\nu}(E)$ vanishes. The [covering number](../FengWangKac/BoltzmannSharpGapCovers.lean) by intervals of radius $r$ is $o(r^{-\sigma/\nu})$. Neither bound implies that $E$ is empty.

### A comparison in terms of the limit density

Keep $p=\sigma/(1-\sigma)$ and $q=\nu/(1-\sigma)$ with $\sigma>0$. Set $Y=M^{-p}$ on the regular set $\mathcal R=(0,\infty)\setminus E$ and $Y=0$ on the singular set $E$. On $\mathcal R$ use the [coefficient](../FengWangKac/BoltzmannPhysicalPeakBudget.lean)

$$
 B_i(t)=1+\sup_{x\in\mathbb R^3}\int_{\mathbb R^3}
 \frac{\langle v\rangle^i f_t(v)}{|v-x|^{2+\nu}}\,dv .
$$

Extend it by zero elsewhere. For each integer $i\ge0$, $\int_s^t B_i(r)\,dr\le K_i(1+t-s)$ for $0\le s\le t$. For one such $i$ and a fixed $G>0$, [Physical.comparison](../FengWangKac/BoltzmannPhysicalPeakComparison.lean) proves that for all $0<s\le t$,

$$
 Y(s)+\frac p2\int_{(s,t)\cap\mathcal R}M(r)^{q-p}\,dr
 \le Y(t)+G\int_s^t B_i(r)\,dr .
$$

This works even without knowing that $E$ has measure zero. Both integrals charge only regular times. The right side involves the limit density itself and carries no defect measure.

On compact regular intervals, the [weighted supremum estimate](../FengWangKac/BoltzmannPhysicalPeakDifference.lean) uses the local integrability of $|v|^{-2-\nu}$ and the integrability of $\langle v\rangle^{-4}$ at infinity. Together with strong convergence on these intervals it gives [uniform control of the approximating potentials](../FengWangKac/BoltzmannPhysicalPeakTransfer.lean) by $B_i$. This gives the [regular interval comparison](../FengWangKac/BoltzmannPhysicalPeakRegular.lean). At each singular time, the excess mass above every finite level is positive. Continuity in $L^1$ gives [continuity of the reciprocal](../FengWangKac/BoltzmannPhysicalPeakZero.lean) from both sides. Stopping at the first zero gives the comparison without the damping integral. Restore the integral first on closed subsets of the regular set, then [exhaust the regular set](../FengWangKac/BoltzmannPhysicalPeakExhaustion.lean).

In fact $Y$ is [absolutely continuous on every compact interval of positive times](../FengWangKac/BoltzmannPeakAbsolutePower.lean). For each $\delta>0$, $\max(Y,\delta)$ is Lipschitz there. For $w=\min(Y,\delta)$, [adding a primitive](../FengWangKac/BoltzmannPeakAbsoluteLow.lean) of $L_\delta=GB_i\mathbf1_{\{Y<2\delta\}}$ makes $w$ nondecreasing. The [sum of absolute increments](../FengWangKac/BoltzmannPeakAbsoluteSpend.lean) of $w$ on disjoint subintervals is at most $\delta+2\int L_\delta$. This tends to zero by dominated convergence because $B_i$ vanishes wherever $Y=0$.

When $0<\sigma<\nu$, put $\theta=\sigma/\nu$. For **all** $T\in E$ and $0<h<T$, the [necessary lower bound](../FengWangKac/BoltzmannPeakCostLower.lean) is

$$
 \int_{T-h}^T B_i(r)\,dr\ \ge\ G^{-1}\min(1,p/2)\,h^\theta .
$$

If $Y$ reaches $h^\theta$ on this interval, apply the comparison from that time to $T$. Otherwise $M^{q-p}\ge h^{\theta-1}$ almost everywhere there by almost everywhere regularity. Apply the comparison to the whole interval. The unit interval bound by itself does not exclude this concentration.

### Detecting every singular time from one slice

Let $u$ be any limit in the approximation scheme, $\sigma\ge0$, $\kappa=2+\sigma$ and $T>0$. Call $T$ regular here when $u$ is essentially bounded in velocity with a common bound on a two-sided time neighborhood of $T$. [Superlevel.regular_height_iff and regular_power_iff](../FengWangKac/BoltzmannSuperlevelTrace.lean) identify this property with either of the following conditions on **the single slice** $u_T$.

* $\|u_T\|_\infty<\infty$.
* For some $m>\kappa$ and $K<\infty$, the integral of $(1-|v-x|^2/r^2)_+u_T(v)$ is at most $Kr^m$ uniformly in $x$ and $0<r\le1$.

The [equalities of exceptional sets](../FengWangKac/BoltzmannSuperlevelSingular.lean) also use the critical weighted inverse moment and the Kato trace with admissible indices. The [spatial tests](../FengWangKac/BoltzmannSuperlevelSpatial.lean) include the weighted Lorentz condition below. When $\sigma>0$ the [right-sided tests](../FengWangKac/BoltzmannSuperlevelTemporal.lean) include finite weak peak norm, logarithmic growth, duration of concentration and the density potential test. These equivalences apply even after an earlier singularity. They do not exclude singular times.

**Forward estimate.** Write $A=-2-\gamma$, $E_M(g)=\int (g-M)_+$ and $V_M(g)=|\{g>M\}|$. [Testing the flux](../FengWangKac/BoltzmannSuperlevelFlux.lean) against $\mathbf 1_{\{g>M\}}$ gives an upper bound $CM^A(MV_M+E_M)$. At a first contact with a barrier, [freeze the superlevel set](../FengWangKac/BoltzmannSuperlevelComparison.lean) and differentiate its integral using the strong $L^1$ equation. This gives the [comparison estimate](../FengWangKac/BoltzmannSuperlevelWindow.lean)
$$
 E_{2M}(u_t)\le 2E_M(u_s)
 \qquad (0\le s\le t,\quad P M^A(t-s)\le 1).
$$
Thus a bounded slice controls a right interval. Conversely, at any singular $T$ each earlier bound $\|u_s\|_\infty\le M$ [forces](../FengWangKac/BoltzmannSuperlevelPeak.lean) $P M^A(T-s)\ge1$.

**Left interval.** The Kato trace and the backward mass estimates improve the growth exponent to some $j\in(-\gamma,3)$ throughout a left interval ending at $T$. Summation over shells bounds the collision potential $\int |w-v|^\gamma u_t(w)\,dw$ there by a constant $K$. [Superlevel.smoothing](../FengWangKac/BoltzmannSuperlevelIteration.lean) gives an essential bound after any positive waiting time $d$ in that interval, including the terminal slice.

For this last step put $g=u_t$, $\chi=\mathbf 1_{\{g>M\}}$ and write $d\mu$ for the full collision measure. [Collision reversal and angular truncation](../FengWangKac/BoltzmannSuperlevelPayment.lean) give the following estimate with a nonnegative second term.
$$
 2\int \chi Q(g,g)\,dv+
 \int (g(v)-M)_+g(v_*) (1-\chi(v'))\,d\mu
 \le 4\beta_2 K M V_M(g).
$$
The [angular lower bound](../FengWangKac/BoltzmannSuperlevelBand.lean) estimates the second term from below by restricting the collision angle and both velocities. Choose an integer $k$ with $k\nu\ge4$ and put $p=3k+1$. Starting at $s$, the [iteration](../FengWangKac/BoltzmannSuperlevelStep.lean) gives
$$
 E_{(2-1/X)M}(u_t)\le X^{-p}
 \qquad (X=2^n,\quad s+d(1-1/X)\le t\le T)
$$
for sufficiently large $M$. The level gap controls the next superlevel volume by $2X^{1-p}/M$. This allows angles of order $X^{-k}$ and a velocity cutoff proportional to $X$, with the discarded tail controlled by the moment of order $p$. The angular gain $X^{k\nu}$ absorbs the volume factor $X^3$ and the factor $X$ from the shrinking time steps. Sending $n$ to infinity gives the height bound $2M$.

### Exclusion of Type I growth

Suppose $\sigma>0$ and put $A=-2-\gamma$. At every singular time $T$ the [left limit](../FengWangKac/BoltzmannLeftPeakTypeII.lean) satisfies
$$
 \lim_{s\uparrow T}(T-s)\|u_s\|_\infty^A=+\infty .
$$
The norm is the essential supremum and may be infinite. Equivalently, one sequence of earlier slices tending to $T$ on which this expression stays bounded implies regularity at $T$. No upper bound between these slices is required. This applies at any finite maximal classical lifespan. A [first loss of uniform entropic chaos](../FengWangKac/BoltzmannLeftPeakGlobal.lean) would require this divergence at a time through which pointwise entropic chaos still holds, together with failure of the right logarithmic test there.

Fix $H,C>0$. For each fixed $T>0$, uniformly in $x$ and $T-Hr^A\le t\le T$ as $r\downarrow0$, we have
$$
 \int_{B_r(x)}u_t(v)\,dv=o(r^2),\qquad
 \int |v-x|^\gamma\min\{u_t(v),C/r\}\,dv=o(r^{-A}).
$$
For the [first estimate](../FengWangKac/BoltzmannLeftPeakCubic.lean), integrate $u_T$ against $\exp(-|v-x|/r)$. The part where $u_T\le K$ contributes $O(Kr^3)$. The remaining contribution divided by $r^2$ is bounded by a constant times $\delta$ plus $\delta^{-2}\int_{\{u_T>K\}}u_T^3$ for every $\delta>0$. Choose $\delta$ small, then $K$ large. [Persistence](../FengWangKac/BoltzmannRadialTracePersistence.lean) transfers this estimate to the earlier slices. For the [second estimate](../FengWangKac/BoltzmannLeftPeakPotential.lean) split at $ar$ and $Rr$, with $0<a<1<R$. After multiplication by $r^A$, the inner part costs $O(Ca^{3+\gamma})$ and the outer part costs $O(R^{-A})$ by the inverse-square estimate. For fixed $a,R$ the middle contribution tends to zero by the first estimate at scale $Rr$.

Consequently [the clipped comparison](../FengWangKac/BoltzmannLeftPeakAmplification.lean) propagates a height bound $C/r$ on any slice of this interval to a bound $DC/r$ on every later slice up to $T$, for any fixed $D>1$ and all sufficiently small $r$. The integral of the loss clipped at $DC/r$ tends to zero. Taking $r=((T-s)/H)^{1/A}$ and $C=1$ proves the asserted divergence.

There is also a [left logarithmic test](../FengWangKac/BoltzmannLeftPeakLog.lean). On an interval $(s,T]$ with $0<s<T$, let $Z>0$ be a measurable majorant of the essential height almost everywhere and set
$$
 J_n=\int_s^T\min\{Z(t)^A,2^{An}\}\,dt .
$$
At a singular $T$, both $J_{n+1}-J_n$ and $J_n/n$ [tend to infinity](../FengWangKac/BoltzmannLeftPeakStep.lean). Indeed, for any $K>0$ and all sufficiently large $n$, both truncations are saturated almost everywhere on $(T-K2^{-An},T)$. This gives a lower bound $K(2^A-1)$ on the increment. An upper bound on $J_n/n$ along any unbounded subsequence for one such $Z$ is thus equivalent to regularity at $T$. Excluding Type II growth for general initial data remains open.

### High superlevel sets at a singular time

Assume $\sigma>0$. Put $A=-2-\gamma$, $\theta=(3+\gamma)/3$ and $p_0=1/\theta$. Here $p_0$ refers to the loss kernel $|z|^\gamma$. The critical trace test below uses a different exponent involving $\gamma+\nu$. Write $V_s(M)=|\{v:u_s(v)>M\}|$ and $E_s(M)=\int(u_s-M)_+$.

For every singular $T>0$, every $p>p_0$ and every fixed $C>0$, the [weak distribution estimate](../FengWangKac/BoltzmannHighTailTypeII.lean) is
$$
 \lim_{s\uparrow T}(T-s)^{(p-3)/A}
 \sup_{M\ge C(T-s)^{-1/A}}M^p V_s(M)=+\infty .
$$
In particular $(T-s)\|u_s\|_{L^{p,\infty}}^{Ap/(p-3)}\to\infty$. There is also an [endpoint lower bound](../FengWangKac/BoltzmannHighTailEndpoint.lean). With $M_i=2^i C(T-s)^{-1/A}$,
$$
 (T-s)\sum_{i\ge0} M_i V_s(M_i)^\theta \ge c(b,\gamma)>0
$$
for all $s<T$ sufficiently close to $T$. The constant is independent of $C$. The starting time of this estimate can depend on $C$. The sum is the dyadic upper tail of the $L^{p_0,1}$ condition. Lean uses finite partial sums, allowing infinite norms.

**Propagation from one slice.** For $M>0$, suppose the loss clipped at $2M$ is bounded by $Z(t)$ uniformly in the center, for almost every $t\in(s,T]$, with $Z$ nonnegative and integrable. Let $P_\gamma=\int_{|z|<1}|z|^\gamma\,dz$. Suppose also
$$
 \sum_{i\ge0}2(P_\gamma+1)(2^iM)^{1-\theta} E_s(2^iM)^\theta\le X,\qquad
 2\beta_2\left(\int_s^T Z(t)\,dt+(T-s)X\right)<\log 2 .
$$
Then the [full loss is bounded by $Z+X$](../FengWangKac/BoltzmannHighTailPropagation.lean) almost everywhere on this interval and the terminal time is regular. Indeed, for $L=2^iM$, a budget below $\log 2$ for the loss clipped at $2L$ gives $E_t(2L)\le 2 E_s(L)$ by [comparison with an increasing threshold](../FengWangKac/BoltzmannHighTailDouble.lean). The increment in passing from $2L$ to $4L$ is bounded by
$$
 2L P_\gamma a^{3+\gamma}+2a^\gamma E_s(L).
$$
Use the height bound $2L$ on the increment at distances below $a$ and the transported excess elsewhere. [Taking $a^3=E_s(L)/L$](../FengWangKac/BoltzmannHighTailPrice.lean) gives the next summand. Zero excess gives zero increment. Induct on the cutoff and pass to the limit, then apply the integral loss smoothing theorem.

At a [singular terminal time](../FengWangKac/BoltzmannHighTailCone.lean), take $M=C(T-s)^{-1/A}$. The integral of the clipped bound is $o(1)$ by the preceding estimate. Thus $(T-s)X$ cannot be small. To pass to volumes, set $U(L)=L^{1-\theta}E_s(L)^\theta$. From $E_s(L)\le L V_s(L)+E_s(2L)$,
$$
 U(L)\le L V_s(L)^\theta+2^{\theta-1}U(2L).
$$
The [discounted remainder](../FengWangKac/BoltzmannHighTailDiscount.lean) tends to zero since $E_s(2^nL)\to0$. This first bounds every $U(2^i M)$ by the Lorentz sum, then [bounds their sum](../FengWangKac/BoltzmannHighTailSum.lean) by a fixed multiple of it. Finally, if $L^p V_s(L)\le K(T-s)^{(3-p)/A}$ above the cutoff, the [geometric sum](../FengWangKac/BoltzmannHighTailWeak.lean) bounds the rescaled Lorentz tail by $K^\theta C^{1-p\theta}/(1-2^{1-p\theta})$. For fixed $K$ this is arbitrarily small upon increasing $C$.

**Testing durations.** Fix $U<T$, $p>p_0$ and put
$$
 B_\delta=\{s\in(U,T):\exists M\ge\delta^{-1/A},\quad M^p V_s(M)>\delta^{(3-p)/A}\}.
$$
At any singular $T$, for every $H>0$ all sufficiently small $\delta>0$ satisfy $(T-H\delta,T)\subset B_\delta$. Thus [the ratio $|B_\delta|/\delta$ tends to infinity](../FengWangKac/BoltzmannHighTailDuration.lean). At a regular $T$ these sets are empty for $U$ sufficiently close to $T$ and $\delta$ sufficiently small. Consequently [a bounded ratio along just one subsequence](../FengWangKac/BoltzmannHighTailCriterion.lean) for some $0\le U<T$ and some $p>p_0$ characterizes regularity at $T$. The [global theorem](../FengWangKac/BoltzmannHighTailGlobal.lean) allows all these choices to depend on $T$. For uniform entropic chaos it suffices to check the condition at times through which pointwise entropic chaos holds. Deriving it for arbitrary data remains open.

### Between the critical trace and loss exponents

Write $h=3+\gamma+\nu$, $p_c=3/h$, $\theta=(3+\gamma)/3$ and $p_0=1/\theta$. Suppose $\sigma>0$ and
$$
 p_c<p\le p_0,\qquad 0<q<\frac{ph-3}{\nu}.
$$
For every fixed $K>0$, [the following implication](../FengWangKac/BoltzmannBalanceTailPower.lean) holds for every sufficiently large $H$, uniformly in the starting time $s>0$.
$$
 \sup_{M\ge1}M^p V_s(M)\le K H^q
 \quad\Longrightarrow\quad [s,s+1/H]\text{ consists of regular times.}
$$
No estimates on the intervening slices are required. The threshold on $H$ is existential. The code does not include equality at the upper bound for $q$. The static [single-slice equivalence](../FengWangKac/BoltzmannBalanceTailSlice.lean) works for all $p>p_c$.

**Proof of the interval estimate.** First take $p<p_0$. Fix $0<g<p-p_c$, a large transition height $V$, $X=V^g$, $a=1-p\theta$ and $e=a+g\theta$. The [excess estimate](../FengWangKac/BoltzmannBalanceTailUniform.lean) propagates
$$
 E_s(M)\le 2^{-p}X M^{1-p}\quad(M>0)
 \quad\Longrightarrow\quad
 E_t(M)\le X M^{1-p}\quad(M>0,\ s\le t\le s+c V^{-e}).
$$
The [initial bound](../FengWangKac/BoltzmannBalanceTailDistribution.lean) follows by summing the distribution estimate if its constant is at most $2^{-p-1}X$ and $V$ is sufficiently large.

1. At all levels up to $M$, bound the loss clipped at the same level by $C X^\theta M^a$. For $M\le1$ use the inverse-square moment and $a\le A$. In the [inductive step](../FengWangKac/BoltzmannBalanceTailClipped.lean) the excess bound at $M/2$ controls the increment from $M/2$ to $M$ by a multiple of $X^\theta(M/2)^a$. The factor $2^a>1$ absorbs this increment. For $M\le V$ the time integral is small, so [doubling the level](../FengWangKac/BoltzmannBalanceTailLow.lean) gives the desired excess bound.
2. For $M\ge V$, suppose a first contact occurs with $E_t(M)=X M^{1-p}$. Then $M V_t(M)\le 2^p X M^{1-p}$ by the preceding level. The derivative of the excess tested from the left is nonnegative. By [the collision identity](../FengWangKac/BoltzmannBalanceTailPayment.lean) the mass escaping the high region, divided by $E_t(M)$, is at most $C X^\theta M^a\le C M^e$.
3. Choose [angular and velocity exponents](../FengWangKac/BoltzmannBalanceTailOrders.lean) $k,\varepsilon>0$ and a moment order $n$ so that
   $$
    3k<p-g,\qquad e+3\varepsilon<k\nu,\qquad n\varepsilon>p-1 .
   $$
   This is possible since $(p-g)h>3$. Use angular width $M^{-k}$ and velocity cutoff $M^\varepsilon$. The superlevel volume is $O(M^{g-p})$ and the discarded mass is $O(M^{-n\varepsilon})$. Thus the [angular lower bound](../FengWangKac/BoltzmannBalanceTailDamping.lean) gives at least $c M^{k\nu-3\varepsilon}$ after division by the excess. This contradicts the upper bound for all sufficiently large $V$, [uniformly in $M\ge V$](../FengWangKac/BoltzmannBalanceTailHigh.lean).
4. [Iterate](../FengWangKac/BoltzmannBalanceTailIteration.lean) on the ranges $0<M\le 2^i$. Work up to a first possible singular time. Full loss bounds on the regular slices justify the angular integrals, but their sizes do not enter the estimates. Pass to the endpoint by continuity in $L^1$. [Splitting at level $r^{-3/p}$](../FengWangKac/BoltzmannBalanceTailGrowth.lean) gives ball growth $O(r^{3-3/p})$, with $3-3/p>-\gamma-\nu$. This [excludes the first singularity](../FengWangKac/BoltzmannBalanceTailLifespan.lean) on the stated interval.
5. As $g\uparrow p-p_c$, $g/e$ tends to $(ph-3)/\nu$. For the chosen $q$, [take $g$ with $q<g/e$](../FengWangKac/BoltzmannBalanceTailExponent.lean) and set $V=H^b$ with $q/g<b<1/e$. At $p=p_0$ first decrease $p$ slightly while retaining the strict inequality for $q$. Only levels $M\ge1$ occur in the distribution hypothesis.

**Consequences.** If $T$ is singular, for every $L,C,K>0$ and all sufficiently large $H$, each $s\in(T-L/H,T)$ has [some $M\ge1$](../FengWangKac/BoltzmannBalanceTailWitness.lean) with
$$
 M>C H^{q/(p-3)},\qquad M^p V_s(M)>K H^q .
$$
The uniform cubic moment allows the first restriction on $M$. For $0\le U<T$, take $C=K=1$ and let $B_H$ be the set of times $s\in(U,T)$ with such an $M$. Then [the product $H|B_H|$ diverges](../FengWangKac/BoltzmannBalanceTailTime.lean). Boundedness along an unbounded subsequence for some $U$ at every positive $T$ is [equivalent to the global classical conclusion](../FengWangKac/BoltzmannBalanceTailGlobal.lean). For uniform entropic chaos one can again restrict to $T$ through which pointwise entropic chaos holds. Obtaining these duration estimates from arbitrary initial data remains open.

### The unweighted endpoint in time and density

Let $A=-2-\gamma$, $p_0=3/(3+\gamma)$ and $\lambda=(2^{p_0+1})^{-1}$. Suppose $\sigma>0$. For $U<T$, $C>0$ and $R>0$ set

$$
 F_R=\{s\in(U,T):\ \exists M>C R^{1/A},\
 M^{p_0}|\{u_s>M\}|>\lambda R^{p_0}\}.
$$

There is a constant $c>0$, independent of $T,U,C$, such that at every singular $T>0$, for **each** $U<T$ and $C>0$ and arbitrarily large $R$, the set $F_R$ [contains an interval](../FengWangKac/BoltzmannLossWindowWitness.lean) $[t-c/R,t]$ with $T-1/R\le t<T$. Thus the upper limit of $R|F_R|$ is at least $c$. The [equivalent test for regularity](../FengWangKac/BoltzmannLossWindowCriterion.lean) at $T$ is that for some $0\le U<T$ and some $C>0$, one has $R|F_R|<c$ for every sufficiently large $R$. A regular time has $F_R=\varnothing$ eventually for a suitable choice of $U$. Testing at all positive times gives the [global equivalence](../FengWangKac/BoltzmannLossWindowGlobal.lean). Failure of uniform entropic chaos forces these intervals at a singular time up to which pointwise entropic chaos holds.

This result uses no velocity weight. It treats $p=q=p_0$ in the notation of the preceding strict power estimate, with an endpoint smallness condition. It gives intervals on a sequence of scales. The strict power argument gives longer intervals on every sufficiently large scale.

#### Proof by the first failing level

Write $\theta=1/p_0$ and choose $p_c<Q<p_0$. At every sufficiently large starting level $N$, the cubic bound supplies $X=B N^{Q-3}$ so that $E_s(M)\le X M^{1-Q}$ holds for all $M\le N$ and $s\ge0$. At each higher level define $Y=XM^{1-Q}$ and $R=X^\theta M^{1-Q\theta}$. Test the excess and the capped collision potential on $[T-1/R,T)$. If no level fails, $L^1$ continuity gives exponent $Q$ at $T$. Thus a singular $T$ forces a [first failure](../FengWangKac/BoltzmannLossWindowSelection.lean) with $E_t(M)>Y$ at some $t\ge T-1/R$. The estimate at $M/2$ still bounds the potential clipped at $M$ by $K R$ on $[T-2^{1-Q\theta}/R,T)$. The moving threshold comparison therefore gives $E_s(M/2)>Y/2$ throughout $[t-c/R,t]$, where one may take

$$
 c=\min(2^{1-Q\theta}-1,\log(2)/(4\beta_2 K)).
$$

Integration of the weak distribution bound starting at $M/2$ contradicts this lower bound, since $R^{p_0}M^{1-p_0}=Y$. It remains to verify $M/2>C R^{1/A}$.

For every $T\ge0$ and fixed $H>0$ one has the [unconditional backward estimate](../FengWangKac/BoltzmannLossWindowBackward.lean)

$$
 \sup_{0\le t\le T,\ T-t\le H M^{-A}} M^2 E_t(M)\longrightarrow 0.
$$

Indeed [translation of the square root](../FengWangKac/BoltzmannLossWindowRoot.lean) by $\xi$ costs at most $|\xi|^2 I(f_0)/4$ in squared $L^2$ distance, including at potentially singular times. If every ball average at radius $r$ is at most $M/2$, the inequality $a^2\le 2(a-b)^2+2b^2$ with $a=\sqrt{u_t(v)}$, $b=\sqrt{u_t(v-\xi)}$, averaged over $|\xi|\le r$, gives $E_t(M)\le r^2 I(f_0)/2$. For each fixed $\rho>0$ the [backward ball bound](../FengWangKac/BoltzmannLeftPeakCubic.lean) gives the required averages for $r=\rho/M$ once $M$ is large. Send $\rho$ to zero. Finally $R=(M^2Y)^\theta M^A$, so $M\le 2C R^{1/A}$ at a failure would give both $M^2Y\ge(2C)^{-A/\theta}$ and $M^2E_t(M)\to0$, a contradiction.

### A finite unweighted bound on the critical mixed line

Suppose $\gamma+\nu<-2$. Set $\theta=(3+\gamma)/3$, $P=3/(3+\gamma+\nu)$ and $A=-2-\gamma$. Take

$$
  P\le p<1/\theta,\qquad q=\frac{p(3+\gamma+\nu)-3}{\nu} .
$$

For $0\le U<T$ and $C,K>0$ let

$$
 F_B=\{t\in(U,T]:\ \exists L>C B^{1/A},\
    L^p|\{v:u_t(v)>L\}|>K B^q\}.
$$

[LossWindow.Critical.criterion](../FengWangKac/BoltzmannCriticalMissCriterion.lean) proves that $T$ is regular if and only if there exist $U,C,K$ as above with $\limsup_{B\to\infty} B |F_B|<\infty$. In particular, for $P<p<1/\theta$ a finite weak $L^{p/q}$ time bound on the unweighted weak $L^p$ norm suffices. At $p=P$ the threshold $K$ is fixed and the density cutoff $C B^{1/A}$ increases. Both the size and the duration constants can be arbitrarily large. At $p=1/\theta$ the [earlier endpoint test](#the-unweighted-endpoint-in-time-and-density) still uses a smallness condition.

**Proof.** Suppose $T$ is singular. For $X$ large, test $E_M(t)\le X M^{1-P}$ on $[T-1/R,T)$ at frequency $R=X^\theta M^{P\nu/3}$. If all levels passed, the [shortened windows](../FengWangKac/BoltzmannCriticalMissEdge.lean) would give a finite [terminal mean](#one-unweighted-time-average-per-radius) by a fixed rescaling of the radius. At a [first failing level](../FengWangKac/BoltzmannCriticalMissFirst.lean) the preceding level bounds the clipped collision potential. The [persistence estimate](../FengWangKac/BoltzmannCriticalMissDetect.lean) gives an entire interval of length $c/R$ on which $E_{M/2}>X M^{1-P}/2$. One may require $M/2>C R^{1/A}$ for any fixed $C>0$. The identity

$$
 M^{p-1} X M^{1-P}= R^q X^{1-q\theta}
$$

gives [an arbitrarily large gain](../FengWangKac/BoltzmannCriticalMissGain.lean) because $1-q\theta>0$. Integrating the distribution function shows that $F_R$ [contains the interval](../FengWangKac/BoltzmannCriticalMissIntervals.lean) for arbitrarily large $R$ and any fixed $C,K$. For any $d>0$, use the same argument with $Cd^{1/A},Kd^q$ and put $B=dR$. This gives $B|F_B|\ge dc$ along a sequence, proving [divergence](../FengWangKac/BoltzmannCriticalMissDuration.lean).

The [global theorem and uniform chaos implication](../FengWangKac/BoltzmannCriticalMissGlobal.lean) use the same choice of $p,q$ throughout. The constants in the test can depend on $T$. The hypotheses on the initial data alone have yet to yield these mixed bounds in the general strictly supercritical range.

### Fractional time moments of the excess

Assume $\gamma+\nu<-2$ and write $\theta=(3+\gamma)/3$, $P=3/(3+\gamma+\nu)$, $e=P\nu/3=1-P\theta$, $E_M(t)=\int(u_t-M)_+$. For fixed $H>0$ and $\alpha>0$ put

$$
 J_\alpha(M,H)=M^e\int_{T-H/M^e}^T
                 \left(\frac{E_M(t)}{M^{1-P}}\right)^\alpha dt.
$$

For **every** $\alpha>\theta$, regularity at $T>0$ is [equivalent](../FengWangKac/BoltzmannCriticalMissPower.lean) to boundedness of $J_\alpha(M,H)$ for all large $M$ for some $H>0$. At $\alpha=\theta$ we require $J_\theta(M,H)<c$ eventually, where $c>0$ is independent of $T,H$. The [global and particle results](../FengWangKac/BoltzmannCriticalMissMomentGlobal.lean) include a common obstruction. If uniform entropic chaos fails, there is a single $T>0$ with pointwise chaos throughout $[0,T]$ at which all the moments with $\alpha>\theta$ have infinite upper limit, for every $H>0$.

For the proof, at each singular time and for any lower cutoff $N$, [persistent excess](../FengWangKac/BoltzmannCriticalMissPulse.lean) gives, for **all sufficiently large** $X$, a level $M\ge N$ and an interval of length $c/(X^\theta M^e)$ on which $E_M>X M^{1-P}$. The interval lies within distance $(1/2+c)/(X^\theta M^e)$ of $T$. In particular if $D_{M,H}(X)$ denotes the time spent above that level on $(T-H/M^e,T]$, then

$$
 X^\theta M^e D_{M,H}(X)\ge c,\qquad
 J_\alpha(M,H)\ge c X^{\alpha-\theta}.
$$

See the [occupation estimate](../FengWangKac/BoltzmannCriticalMissOccupation.lean) and [moment comparison](../FengWangKac/BoltzmannCriticalMissMoment.lean). Conversely at any regular time all the integrands vanish for large $M$. The [duration test](../FengWangKac/BoltzmannCriticalMissCut.lean) need only rule out the first inequality along an unbounded set of $X$, uniformly for $M$ above a fixed cutoff.

### Sampling at geometric times

Let $A=-2-\gamma$ and take $P\le p<1/\theta$, $q=(p(3+\gamma+\nu)-3)/\nu$. Fix $B\ge1$ and a set of lags $G$ meeting $[s,Bs]$ for all sufficiently small $s>0$. For example, [any geometric sequence](../FengWangKac/BoltzmannCriticalMissGrid.lean) $a\rho^n$ with $a>0$, $0<\rho<1$ works with $B=1/\rho$. Then $T$ is regular [if and only if](../FengWangKac/BoltzmannCriticalMissGridCriterion.lean) there are $C,K>0$ such that for every sufficiently small $r\in G$ with $r>0$,

$$
 \sup_{L>C r^{-1/A}} L^p|\{v:u_{T-r}(v)>L\}|\le K r^{-q}.
$$

In particular for $p=P$ one can use a uniform weak $L^P$ bound on the sampled slices alone. [Global continuation and uniform chaos](../FengWangKac/BoltzmannCriticalMissGridGlobal.lean) allow the grid to depend on $T$.

**Proof.** Use [the first failing level](../FengWangKac/BoltzmannCriticalMissWide.lean) with $M/d$ in place of $M/2$ for the preceding estimate. Fix $d\ge2$ with $1+B\le d^e$. At frequency $R=X^\theta M^e$ take $H>0$ small enough that $BH\le\log(2)/(4\beta_2 dK_0)$, where $K_0$ is the constant in the induction bound for the clipped potential. The bound at $M/d$ covers the longer interval $[T-Hd^e/R,T)$ and gives a bound $dK_0 R$ at $M$. Thus the excess estimate [persists backwards](../FengWangKac/BoltzmannCriticalMissWideTime.lean) for time $BH/R$ from a failure at lag at most $H/R$. It holds for all lags $[H/R,BH/R]$. At a singular time one can still impose any fixed lower cutoff $M/2>C'R^{1/A}$ [along unbounded frequencies](../FengWangKac/BoltzmannCriticalMissWideDetect.lean). Using $1-q\theta>0$ as in the mixed norm proof gives [failure of the displayed distribution estimate](../FengWangKac/BoltzmannCriticalMissRatio.lean) for every lag in each such interval, however large $C,K$ are.

#### One cutoff per sampled lag

For a prescribed $B$ there are $H,c>0$, independent of $G,T$, with the following [equivalent test](../FengWangKac/BoltzmannCriticalMissOneTest.lean). There exist fixed $\delta,N>0$ such that for arbitrarily large $X$ one has, at **every** $r\in G\cap(0,\delta)$,

$$
 L=\frac12\left(\frac{H}{X^\theta r}\right)^{1/e}\ge N
 \quad\Longrightarrow\quad E_L(T-r)\le cX L^{1-P}.
$$

For each choice of $X$ the formula determines just one cutoff per lag. To see this, drop the restriction $M/2>C'R^{1/A}$ in the preceding argument. One then gets persistence for [all sufficiently large amplitudes](../FengWangKac/BoltzmannCriticalMissAllHeights.lean) at some $M\ge2dN$. At a sampled lag in $[H/R,BH/R]$ one has [$M/(2d)\le L\le M/2$](../FengWangKac/BoltzmannCriticalMissLevel.lean). Monotonicity gives a [strict violation](../FengWangKac/BoltzmannCriticalMissGridLevel.lean) with $c=(2d)^{1-P}/2$. This also gives [global and particle versions](../FengWangKac/BoltzmannCriticalMissOneGlobal.lean). Proving a sampled bound from general strictly supercritical data remains open.

### The intermediate mixed endpoint

Set $\theta=(3+\gamma)/3$, $P=3/(3+\gamma+\nu)$, $A=-2-\gamma$. In the strictly supercritical case take

$$
 P\le p\le 1/\theta,\qquad q=\frac{p(3+\gamma+\nu)-3}{\nu},\qquad
 w=3P(1-q\theta).
$$

This treats equality in the time exponent with a velocity weight and a smallness condition. [MixedWindow.weak_criterion](../FengWangKac/BoltzmannMixedWindowWeak.lean) supplies $K,c>0$ independent of $T>0$. Put $g_t(v)=\langle v\rangle^{w/p}u_t(v)$. Regularity at $T$ is equivalent to the existence of $0\le U<T$ and $C>0$ such that for all sufficiently large $B$,

$$
 B\,\big|\{t\in(U,T]:\ \exists M>C B^{1/A},\
       M^p|\{g_t>M\}|>K B^q\}\big|\le c .
$$

For $p>P$ this is a weak time test of exponent $p/q$ on the high-density part of the weighted weak $L^p$ norm. At $p=1/\theta$ one has $w=0$ and $p/q=1$. At $p=P$ the threshold in the distribution test is constant, while the lower density cutoff still grows with $B$. There is also a [joint test](../FengWangKac/BoltzmannMixedWindowCriterion.lean) replacing the expression $M^p|\{g_t>M\}|$ by $M^p V^w V_M(t,V)$ and allowing any $V\ge1$ in the event. Each such joint event implies a weighted event at level $V^{w/p}M$. On regular intervals high moments and the height bound give uniform decay of the weighted distribution tail. The [global theorem](../FengWangKac/BoltzmannMixedWindowGlobal.lean) applies to all these powers, with the usual restriction to times preceded by pointwise entropy convergence sufficient for uniform chaos.

**Proof of the lower bound at a singular time.** Use the first failing level as in the unweighted endpoint proof, this time with a sufficiently long fixed multiple of the inverse frequency. Write $Y=XM^{1-Q}$, $z=XM^{P-Q}$, $B=X^\theta M^{1-Q\theta}$ and $V=\max(1,(\delta/z)^{1/(3P)})$. The [contact argument](../FengWangKac/BoltzmannMixedWindowMean.lean) forces an integral of $E_M(t,V)$ at least a constant times $Y/B$ on $[T-H/B,T]$. The preceding level bounds the integrand by $2^{Q-1}Y$. Thus it exceeds $\eta Y$ on a [set of measure greater than $c/B$](../FengWangKac/BoltzmannMixedWindowFraction.lean), with $\eta,c>0$ independent of the level. The [power identity](../FengWangKac/BoltzmannMixedWindowScaling.lean) is

$$
 M^{p-1}Y=B^q z^{1-q\theta},\qquad z^{1-q\theta} V^w\ge\delta^{1-q\theta}.
$$

Integrating the distribution bound for levels above $M$ would give $E_M(t,V)\le 2KB^q V^{-w}M^{1-p}$, impossible for $K=\eta\delta^{1-q\theta}/2$. This proves the lower bound on a sequence $B\to\infty$ at each singular time. An a priori estimate below the threshold for arbitrary data is still needed.

### Frequency of high-density windows

Retain $P,\theta,A,p,q,w,g$ from the [mixed endpoint](#the-intermediate-mixed-endpoint). For $D,c,K,C>0$ mark the index $j\ge0$ if, with $B=2^j$,

$$
 B\,\big|\{t\in(T-D/B,T]:\ \exists M>C B^{1/A},\
       M^p|\{g_t>M\}|>K B^q\}\big|>c.
$$

[FrequentWindow.common](../FengWangKac/BoltzmannFrequentWindowCommon.lean) gives $D,c>0$, an integer $m>0$ and thresholds $K=K(q)>0$. At every singular time $T$ there is a strictly increasing sequence $j_i$ common to **all** the exponents, including $q=0$, and to every $C>0$. For each choice, all sufficiently large $i$ have $j_i\le mi$ and $j_i$ marked. Thus for all sufficiently large $n$ there are [more than $n/(2m)$ marked indices](../FengWangKac/BoltzmannFrequentWindowCount.lean) in $0,\ldots,n$. Having at most that many along an unbounded subsequence for some $C>0$ [characterizes regularity at $T$](../FengWangKac/BoltzmannFrequentWindowCriterion.lean). These constants are independent of $T$. [Failure of uniform chaos](../FengWangKac/BoltzmannFrequentWindowGlobal.lean) would force a common sequence at a time through which pointwise entropic chaos holds.

**Proof.** Fix $P<Q<1/\theta$. For each $i$ start the excess comparison at $N_i=W^i$ with $X_i=G N_i^{Q-3}$, where $G$ controls the cubic moment. Select a [first failing level](../FengWangKac/BoltzmannFrequentWindowFirst.lean) $M_i\ge N_i$ with control at every level up to $M_i/2$. At a fixed level a larger $X$ raises the threshold and shortens the time window. Hence $M_{i+1}>M_i/2$. The [frequencies](../FengWangKac/BoltzmannFrequentWindowOrder.lean) $B_i=X_i^\theta M_i^{1-Q\theta}$ satisfy $B_{i+1}\ge 2 B_i$ for $W$ large enough.

Choose $d>(Q-3)/(Q-P)$. If $M_i\ge N_i^d$, then the velocity cutoff $V_i=\max(1,(\delta/(X_i M_i^{P-Q}))^{1/(3P)})$ exceeds $M_i^\varepsilon$ for some $\varepsilon>0$ at large $i$. The [weighted cubic bound](../FengWangKac/BoltzmannFrequentWindowRemote.lean) contradicts the required exterior excess on the active set. Consequently $M_i<N_i^d$ eventually. Setting $j_i=\lfloor\log_2 B_i\rfloor$ gives the linear bound. [Rounding down](../FengWangKac/BoltzmannFrequentWindowDyadic.lean) enlarges the time window, lowers the thresholds and costs at most a factor two in $c$.

### Logarithmic lower bound for the mixed weak norm

For $q>0$ let $Z$ be any nonnegative measurable function satisfying, almost everywhere on $(U,T]$ with $0\le U<T$,

$$
 M^p|\{g_t>M\}|\le Z(t)^q\qquad(M\ge1).
$$

[TruncatedWindow.lower](../FengWangKac/BoltzmannTruncatedWindowLower.lean) supplies $\varepsilon>0$ such that at every singular $T$ and for every $U$, all sufficiently large $n$ satisfy
$$
 \int_U^T\min(Z(t),2^n)\,dt>\varepsilon n.
$$
The threshold in $n$ is uniform in $Z$. Indeed let $\eta=\min(1,K^{1/q})$. A marked window with $C=1$ inside $(U,T]$ contributes at least $\eta c$ to the integral of $\eta 2^j\mathbf1_{\{Z\ge\eta 2^j\}}$. The [pointwise sum](../FengWangKac/BoltzmannTruncatedWindowLayers.lean) through $n$ is at most $2\min(Z,2^n)$. Use the preceding count after discarding finitely many initial indices. At a regular time the uniform height and polynomial moments give [a constant envelope](../FengWangKac/BoltzmannTruncatedWindowRegular.lean) on a short left interval.

Thus an upper bound $\varepsilon n$ along a subsequence suffices for regularity. At $p=q=1/\theta$ this is a test on the unweighted weak $L^{1/\theta}$ norm. The [global conclusions](../FengWangKac/BoltzmannTruncatedWindowGlobal.lean) include the same reduction for uniform chaos. An unconditional estimate below the required logarithmic coefficient for arbitrary data remains open.

### A critical distribution threshold

Let $\gamma+\nu<-2$ and put $P=3/(3+\gamma+\nu)>3$ and $e=P\nu/3$. Here $P$ is the exact critical exponent. The velocity variable is three-dimensional, with $\langle v\rangle=(1+|v|^2)^{1/2}$. Write

$$
 E_M(t,U)=\int_{\langle v\rangle\ge U}(u_t(v)-M)_+\,dv,\qquad
 V_M(t,U)=|\{v:\langle v\rangle\ge U,\ u_t(v)>M\}|.
$$

For each $0<a<e$ there exists $\delta>0$, independent of $T>0$, such that **regularity at $T$ is equivalent to**

$$
 E_M(t,U)\le \tfrac12\delta\,U^{-3P}M^{1-P}
 \quad\text{for all sufficiently large }M,\quad T-M^{-a}<t<T,\quad U\ge1 .
$$

This is [CriticalTail.criterion](../FengWangKac/BoltzmannCriticalTailCriterion.lean). Only the lower threshold for $M$ may depend on $T$. No regularity before $T$ or bound on the full loss rate is assumed. If $0<a<2e/(P-1)$, [CriticalTail.detection](../FengWangKac/BoltzmannCriticalTailGlobal.lean) gives the equivalent volume test with a possibly different $\delta>0$. For some $\varepsilon>0$ require

$$
 V_M(t,U)\le\delta\,U^{-3P}M^{-P}
 \quad\text{for all sufficiently large }M,\quad T-M^{-a}<t<T,\quad 1\le U<M^\varepsilon .
$$

In particular one can use any fixed positive $\varepsilon$. If this test holds at every $T>0$, the trajectory has a global classical representative with all the stated conclusions. For uniform entropic chaos it suffices to check the test at each $T$ with pointwise entropic chaos throughout $[0,T]$. Conversely, failure of uniform chaos would give one such $T$ with violations at arbitrarily large $M$ for **every** $\varepsilon>0$. The available estimates do not establish the required critical smallness for general data.

#### Proof of the threshold

Choose $Q>P$ with $b_Q=1-Q\theta>a$, $\theta=1+\gamma/3$. The iteration propagates bounds on the total excess $E_M(t,1)$ by $XM^{1-Q}$ and on the capped potential by $KX^\theta M^{b_Q}$, in left windows of length $H M^{-b_Q}$. One starts far enough up the density scale that the longer windows at level $M/2$ fit into $(T-M^{-a},T)$, and takes $X$ large enough to start the induction from the trivial mass bound. The constants $K,H$ are fixed before choosing $X$.

At a possible [failure of descent](../FengWangKac/BoltzmannCriticalTailStep.lean) the excess is at least $XM^{1-Q}$. Put $z=XM^{P-Q}$. The test at $U=1$ gives $z\le\delta$. At $U=(\delta/z)^{1/(3P)}$, the exterior excess is at most half the target. Use the [angular escape estimate](../FengWangKac/BoltzmannCriticalTailEscape.lean) with length scale $r=L z^{1/3}M^{-P/3}$. The lower bound for the escape rate is proportional to $U^{-3}r^{-\nu}$. The upper bound to overcome is proportional to $X^\theta M^{b_Q}=z^\theta M^e$. Since $1/P=\theta+\nu/3$, their ratio is bounded below by a constant times $\delta^{-1/P}$. Choosing $\delta$ small rules out the failure uniformly. The [iteration](../FengWangKac/BoltzmannCriticalTailEndpoint.lean) and $L^1$ continuity give the strictly better exponent $Q$ at $T$. The converse follows from a local height bound.

For the [volume version](../FengWangKac/BoltzmannCriticalTailLight.lean), take $(P-1)/2<d<e/a$. At a time $T-M^{-ad}<t<T$, all the volume bounds for levels between $M$ and $M^d$ apply. Sum the dyadic inequalities $E_L\le L V_L+E_{2L}$ up to $M^d$. Uniform weighted cubic estimates bound the remainder by $C U^{-3P}M^{-2d}$. They also control $V_M$ by $C_n U^{-n}M^{-3}$ for any integer $n$, which [removes the region](../FengWangKac/BoltzmannCriticalTailExterior.lean) $U\ge M^\varepsilon$.

### Critical occupation on geometric radii

Write $\kappa=-\gamma-\nu>2$ and
$m_t(x,r)=\int_{\overline B(x,r)}u_t(v)\,dv$. Take a set $E$ of radii
such that every $0<r\le a$ admits some $R\in E$ with $r\le R\le Br$,
for some $0<a\le1$ and $1\le B<\infty$. For instance one can use
[the dyadic sequence](../FengWangKac/BoltzmannMassWindowsGrid.lean)
$a2^{-n}$. At $T>0$, [MassWindows.rare_iff](../FengWangKac/BoltzmannMassWindowsWeak.lean)
characterizes regularity by the existence of such a family and some
$s\in[0,T)$ with

$$
 \liminf_{A\to\infty}\ \sup_{R\in E,\,R>0}
 A R^{-\nu}
 \left|\left\{z\in(s,T):\exists x,\ m_z(x,R)>A R^\kappa\right\}\right|=0.
$$

Both the radius and the level are fixed before the time distribution is
taken. The center may vary with time. The test only needs a sequence of
levels tending to infinity. It is enough to check endpoints of intervals
of pointwise chaos to obtain [time-uniform entropic chaos](../FengWangKac/BoltzmannMassWindowsGlobal.lean).

The key [persistence theorem](../FengWangKac/BoltzmannMassWindowsDuration.lean)
gives a common $d>0$ for all singular times of a given solution.
For every singular $T$, every $s<T$ with $s\ge0$, every $a>0$, and
**every sufficiently large $K$**, there are $0<r\le a$ and
$I=(t-dr^\nu/K,t)\subset(s,T)$ with the following two properties.

* The maximal cap mass at scale $r$ exceeds $K r^\kappa/2$ throughout $I$.
* On the closure of $I$, cap masses at every $R\ge2r$ are at most $KR^\kappa$.

Choose $s<\tau<T$ and consider violations of the cap bound at times in
$[\tau-r^\nu,T]\cap[0,T]$. If none exist, the
[critical ball criterion](#finite-critical-ball-growth-without-symmetry)
gives regularity. Choose a [violating radius](../FengWangKac/BoltzmannMassWindowsFirst.lean)
greater than half the supremum. Unit mass bounds this supremum by
$K^{-1/\kappa}$. Thus all coarser bounds hold on the required longer
interval when $1+d\le 2^\nu$. The upper derivative estimate for the
maximum preserves half its mass for the indicated duration. Enlarging
$r$ to a sampled radius changes the normalized threshold and duration
by only fixed factors.

### Moving centers at the weak time endpoint

The same geometric sampling test works for both observables
$$
 D_z(x,R)=R^{-\kappa}\sup_{|h|\le R}\int_{B(x,R)}
       |\sqrt{u_z(v-h)}-\sqrt{u_z(v)}|^2\,dv,\qquad
 G_z(x,R)=R^{2-\kappa}\int_{B(x,4R)}|2\nabla\sqrt{u_z}|^2 .
$$
For either $F=D$ or $F=G$, the
[weak time endpoint theorem](../FengWangKac/BoltzmannFixedBallMovingGlobal.lean)
characterizes regularity at $T>0$ by the existence of $s$ and a geometric
family $E$ as above such that
$$
 \liminf_{A\to\infty}\ \sup_{R\in E,\,R>0}
 A R^{-\nu}\left|\{z\in(s,T):\exists x,\ F_z(x,R)>A\}\right|=0 .
$$
In this formula the center can change at each time and there is no
logarithmic loss. Choose $J\ge2$ so that $1024U^\kappa\le U^3$ for
every $U\ge J$. For each persistent cap interval at radius $r$, sample
one radius $R$ between $Jr$ and $BJr$. Applying the translation alternative
at $U=R/r$ gives a [large increment throughout the interval](../FengWangKac/BoltzmannFixedBallMovingPulse.lean)
with normalized level $K/[8(BJ)^\kappa]$. The coarser cap bound excludes
the competing alternative. Combining the duration and this level gives
a positive lower bound on the expression in the liminf at every
sufficiently large $A$. On a regular interval, the uniform local Fisher
bound makes both exceptional time sets null at all high levels.

[FixedBall.endpoint_global_iff and endpoint_chaos](../FengWangKac/BoltzmannFixedBallMovingGlobal.lean)
allow a separate choice of any moving or fixed center test at each $T$.
For uniform entropic chaos, only the endpoints of intervals of pointwise
entropic chaos need to be tested.

### Holding the center fixed in time

Let $\ell(R)=1+|\log R|/\log 2$. For each of the following observables,
regularity at $T>0$ is equivalent to the existence of $0\le s<T$ and
$a>0$ with

$$
 \liminf_{A\to\infty}\ \sup_{0<R\le a,\,x\in\mathbb R^3}
 \frac{A\ell(R)}{R^\nu}
 \left|\{z\in(s,T):F_z(x,R)>A\}\right|=0.
$$

* [Ball mass](../FengWangKac/BoltzmannFixedBallCriterion.lean) uses
  $F_z=R^{-\kappa}m_z(x,R)$.
* [Local translations](../FengWangKac/BoltzmannFixedBallFisher.lean) use
  $F_z=R^{-\kappa}\sup_{|h|\le R}\int_{B(x,R)}
  |\sqrt{u_z(v-h)}-\sqrt{u_z(v)}|^2\,dv$.
* [Local Fisher energy](../FengWangKac/BoltzmannFixedBallFisher.lean)
  uses $F_z=R^{2-\kappa}\int_{B(x,4R)}|2\nabla\sqrt{u_z}|^2$.

Here the same center is used throughout each time measurement.
The logarithm is a loss in the sufficient test. The proof does not
establish its necessity. The [global equivalence and uniform chaos theorem](../FengWangKac/BoltzmannFixedBallConsequences.lean)
allow the choice of test to depend on $T$.

**Why the center can be fixed.** Put
$P_r(z,y)=\int \max(r,|v-y|)^{-\kappa}u_z(v)\,dv$.
At the midpoint of the interval $I$ above, select a maximizing center $y$.
Let $V(z)$ be the maximum over $x$ of the radius-$r$ quadratic cap integral
times $(1+|x-y|^2/(512r)^2)^{-3}$. Under the coarser bounds the
[one-sided derivative estimate](../FengWangKac/BoltzmannFixedBallSpeed.lean)
and [time integration](../FengWangKac/BoltzmannFixedBallMotion.lean) give

$$
 r^\nu (V(t_1)-V(t_0)) \le C K r^\kappa
       \int_{t_0}^{t_1} [K+P_r(z,y)]\,dz .
$$

Choose $t_1$ to be the midpoint and move $t_0$ backward until the
integral is $\delta r^\nu$, where $\delta\le d/2$ and $C\delta\le1/4$.
On this entire interval $V(z)>Kr^\kappa/4$. The decay of the spatial
factor and the coarser growth bound [locate the maximum](../FengWangKac/BoltzmannFixedBallLocate.lean)
within $2^{21}r$ of $y$. Consequently $m_z(y,(2^{21}+1)r)>Kr^\kappa/4$
throughout the interval. This also gives an
[intrinsic test](../FengWangKac/BoltzmannFixedBallTest.lean)
using the pressure integral directly. The
[dyadic upper bound](../FengWangKac/BoltzmannFixedBallLog.lean)
$P_r(z,y)\le 131072K\ell(r)$ then shows that
$K\ell(r)(t_1-t_0)\ge\delta r^\nu/131073$.

For the other observables, enlarge the observation radius by a fixed
factor $J$ chosen with $J^{3-\kappa}$ sufficiently large. The alternative
of still larger mass at the enlarged radius is incompatible with the
coarser growth bound. The [translation alternative](../FengWangKac/BoltzmannFixedBallDetector.lean)
therefore provides a large increment at the original center throughout
the same interval. The local translation inequality bounds that
increment by the Fisher energy times the squared displacement.
The [common argument](../FengWangKac/BoltzmannFixedBallRegular.lean)
absorbs a fixed change of radius and threshold in the liminf.
Deriving any of these tests for arbitrary strictly supercritical data
remains open.

### Unweighted ball occupation on angular time windows

Fix $\kappa=-\gamma-\nu>2$, $T>0$ and $H>0$. Write
$$
 I_r=(T-Hr^\nu,T),\qquad
 E_r(A)=\left\{t\in I_r\ \middle|\ \exists x,\,
                 \int_{\overline B(x,r)}u_t(v)\,dv>A\right\}.
$$
For each viscosity limit the following are equivalent.

* $T$ is regular.
* $\displaystyle\lim_{r\downarrow0}r^{-\kappa-\nu}\sup_{A>0} A\,|E_r(A)|=0$.
* For every $\delta>0$, for all sufficiently small $r>0$, every open interval
  $(s,t)\subset E_r(A)$ at every height $A>0$ satisfies $A(t-s)\le\delta r^{\kappa+\nu}$.

The [two equivalences](../FengWangKac/BoltzmannFreeConeCriterion.lean) use no
velocity weight. The last condition tests one interval at a time. The center
may vary throughout the interval. The proof also gives equivalence with
uniform vanishing of $r^{-\kappa}$ times the ball masses in the cone.
The [global result](../FengWangKac/BoltzmannFreeConeGlobal.lean) uses the last
test at every positive time. For time-uniform entropy chaos it suffices to
check the test at times $T$ with pointwise chaos throughout $[0,T]$.
Failure of time-uniform chaos would give a single such $T$ and sustained
exceedances at arbitrarily small radii for every choice of $H>0$.
The argument leaves open how to exclude these exceedances for arbitrary data.

**Persistence of a peak.** Write $P_r(t)$ for the supremum of
$\int(1-|v-x|^2/r^2)_+u_t(v)\,dv$ over the centers. Put $\alpha=\nu/12$.
Given $W\ge1$, a bound $P_s\le W r^{-\alpha}s^{\kappa+\alpha}$
for $2r\le s\le1$ gives the [upper derivative estimate](../FengWangKac/BoltzmannFreeConeMotion.lean)
$$
 r^\nu P'_r\le C W^2 r^\kappa
$$
almost everywhere at the relevant times and sufficiently small radii.
Near partners cost at most a constant times $r^\gamma P_r^2$ before
rescaling. At a peak the grazing term has a sign. For distant partners the
[choice of angular cutoff](../FengWangKac/BoltzmannFreeConePartner.lean)
gains $2\alpha$ powers of the ratio of the radius to the separation.
This pays for the loss $\alpha$ in the [coarse mass bound](../FengWangKac/BoltzmannFreeConeSum.lean).

Use $W(r)=1+Xr^\alpha$, where $X$ absorbs all radii above the starting
scale. The [descent](../FengWangKac/BoltzmannFreeConeDescent.lean)
works on the shorter closed cone of width $(H/2)r^\nu$. A violation of
$P_r\le\eta W(r)r^\kappa$, with $0<\eta\le1$, forces a
[whole interval](../FengWangKac/BoltzmannFreeConePulse.lean) of length
$d r^\nu/W(r)$ above half the threshold. Here $d>0$ is independent of $X$.
Only radii $s\ge2r$ enter the derivative estimate, so the larger cones
supply the extra time. The two factors $W(r)$ cancel in the product of
the height and length. Taking $r$ small gives [pointwise decay](../FengWangKac/BoltzmannFreeConeAttenuation.lean)
at every prescribed positive level.

**High velocities.** Even a finite uniform bound on $r^{-\kappa}P_r$
on the cone gives [rapid decay in the center](../FengWangKac/BoltzmannAngularWindowTail.lean).
For every $m>0$ and $\epsilon>0$, at sufficiently large $|y|$ the cap
centered at $y$ has mass at most $\epsilon\langle y\rangle^{-m}r^\kappa$
uniformly on that cone. To see this, fix $Y=4+|y|$ and use the comparison
radius $Rr=Y^b r$ and angular parameter $K=Y^k$ with $(b-k)\nu>3$.
[High moments](../FengWangKac/BoltzmannAngularWindowEntry.lean) handle the
entry radii. The localized maximum decays over a time proportional to
$(Rr)^\nu$, gaining a factor $\exp(-cY^{(b-k)\nu-3})$ that
[absorbs every polynomial](../FengWangKac/BoltzmannAngularWindowDelay.lean).
The [nested neighborhoods](../FengWangKac/BoltzmannAngularWindowRegion.lean)
keep the same $Y$ through the [recursion](../FengWangKac/BoltzmannAngularWindowDecay.lean).
Thus the finite cone bound plus vanishing on each bounded set of centers
already [gives regularity](../FengWangKac/BoltzmannAngularWindowRegular.lean)
by recovery of the weighted estimate below.

### Critical ball masses on the angular time scale

Let $\kappa=-\gamma-\nu>2$ and fix any $H>0$. There is a $\delta>0$,
independent of $T>0$, such that [regularity at time $T$](../FengWangKac/BoltzmannWindowMassGlobal.lean)
is equivalent to the following condition for some $z>0$ and all sufficiently
small $r>0$:
$$
 \langle x\rangle^{9/\nu}\int_{\overline B(x,r)}u_t(v)\,dv\le\delta r^\kappa,
 \qquad T-Hr^\nu<t<T,\quad \langle x\rangle< r^{-z}.
$$
The test uses just one radius for each time window. It permits the choice
of $z$ and the upper cutoff on $r$ to vary with $T$. The threshold can
depend on $H$. The proof of necessity works for every $\delta>0$.
The [high velocity moments](../FengWangKac/BoltzmannWindowMassRemote.lean)
supply the estimate outside the tested region.

Testing at all positive times is equivalent to global classical continuation
with the particle conclusions. If time-uniform entropic chaos fails, there
is one positive $T$ with entropy chaos throughout $[0,T]$ for which, for
every $H>0$, there is $\delta>0$ such that every $z>0$ admits violations
at arbitrarily small radii. The test remains to be verified from general
initial data alone.

**Local escape.** Set $h=3-\kappa$, $M=\eta r^{-h}$, and fix a partner
cutoff $R$ from the uniform second moment and cubic integral. At velocity
$x$ use the angular band $(a,2a]$ with
$a=r/(2(1+R)\langle x\rangle^{3/\nu})$.
When the partner bracket is bounded by $R$, the displacement stays in
$\overline B(0,r)$. The [local return estimate](../FengWangKac/BoltzmannWindowMassTarget.lean)
therefore needs at most $M^{-1}\int_{\overline B(x,r)}u_t$ for the
volume of the target set. First integrate over the band depending on $x$,
then over velocities. Its angular mass compensates the factor
$\langle x\rangle^{-3}$ in the kinetic lower bound. This gives
[an escape term](../FengWangKac/BoltzmannWindowMassLeak.lean)
at least $c r^{-\nu}E_M(t,1)$ if $\delta$ is small relative to $\eta$.

**Descent.** Inside the ball, the potential clipped at $M$ costs at most
$C_\gamma\eta r^{-\nu}$. On larger balls the test holds on longer
intervals. The [doubling estimate](../FengWangKac/BoltzmannWindowMassPressure.lean)
costs a geometric sum with ratio $2^{-\nu}$ plus a fixed outer contribution.
For a fixed $Q>3/h$, choose $\eta$ and then $\delta$ small enough for
[negative drift](../FengWangKac/BoltzmannWindowMassSteep.lean)
when $E_M\ge XM^{1-Q}$ and $E_{M/2}\le X(M/2)^{1-Q}$.
An [iteration in height](../FengWangKac/BoltzmannWindowMassStep.lean)
with waiting times proportional to $r^\nu$ yields $E_M(T,1)\le XM^{1-Q}$
and hence regularity. [Enlarging the tested radius](../FengWangKac/BoltzmannWindowMassExpand.lean)
by a fixed factor allows arbitrarily short windows.

### One unweighted time average per radius

Let $u$ be any viscosity limit, $\gamma+\nu<-2$, $\kappa=-(\gamma+\nu)$ and $T>0$. Define the excess $E_M(t)=\int_{\mathbb R^3}(u_t-M)_+\,dv$ and its [normalized terminal mean](../FengWangKac/BoltzmannAdaptiveMean.lean)

$$
 \mathcal A_T(r)=r^{-\kappa-\nu}
 \int_{T-r^\nu}^{T} E_{r^{\kappa-3}}(s)\,ds .
$$

[Adaptive.mean_criterion](../FengWangKac/BoltzmannAdaptiveMeanCriterion.lean) gives the equivalence

$$
 T\text{ is regular}\quad\Longleftrightarrow\quad
 \limsup_{r\downarrow0}\mathcal A_T(r)<\infty .
$$

The bound can be arbitrarily large. No velocity weight or separate estimate on shorter intervals enters the test. In density variables $M=r^{\kappa-3}$, $P=3/(3-\kappa)$ and $e=P\nu/3$, this asks for $\int_{T-M^{-e}}^T E_M(s)\,ds=O(M^{1-P-e})$. At a regular time the integrand vanishes throughout the window for all sufficiently large $M$. At a singular time the normalized mean exceeds every fixed constant along a sequence of radii.

**From an average to a ball estimate.** Suppose $\mathcal A_T(r)\le X$ at all sufficiently small radii. The first objective is the [terminal cone estimate](../FengWangKac/BoltzmannAdaptiveCone.lean)

$$
 T-t\le r^\nu/4,\quad t\in[0,T]\quad\Longrightarrow\quad
 \sup_y \int_{\overline B(y,r)}u_t(v)\,dv\le C r^\kappa .
$$

1. At a localized maximum of a quadratic cap of radius $r$, assume ball growth $K a^\kappa$ at all radii $a\ge r$. For a distant partner at distance $d$, use an [angular cutoff](../FengWangKac/BoltzmannAdaptiveRatio.lean) with parameter $\min((d/r)^{1/8},Q^{1/8})$, where $Q r$ is the localization width. Write $\zeta=\nu/8$. The [exterior estimate](../FengWangKac/BoltzmannAdaptiveOuter.lean) costs a constant times
   $$
    K r^\kappa \big(r^\zeta\mathcal P_{r,\kappa+\zeta}
                       +Q^{-\zeta}\mathcal P_{r,\kappa}\big)
   $$
   in units of $r^\nu$ times the drift. Here $\mathcal P_{r,b}(x)=\int\max(r,|v-x|)^{-b}u_t(v)\,dv$. The first term in parentheses is summable over shells. Choosing $Q$ large by unit mass controls the second. The [upper increment](../FengWangKac/BoltzmannAdaptiveIncrement.lean) is at most $U K^2 r^{\kappa-\nu}$ times the elapsed time, with $U$ independent of $K$ and $r\le1$.
2. For the [induction](../FengWangKac/BoltzmannAdaptiveSeed.lean), fix a small $\delta>0$ depending on $U,\nu$. Choose $m\in(0,1]$ with $X m^{\kappa+\nu}\le\delta/8$, then $K$ large enough that $K m^\nu\ge1$ and $(4\pi/3)m^{\kappa-3}\le K/4$. Work first on $T-t\le(mr)^\nu/4$. The estimate at twice the radius and above provides growth with constant $16K$ throughout the preceding interval of length $\delta r^\nu/K$. The mean at radius $mr$ supplies a time there with $E_{(mr)^{\kappa-3}}\le K r^\kappa/4$. Every cap then has mass at most $K r^\kappa/2$. The [one-sided increment](../FengWangKac/BoltzmannAdaptiveAdvance.lean) costs at most the other half. Unit mass starts the induction. [Enlarging the radius](../FengWangKac/BoltzmannAdaptiveNarrow.lean) by $1/m$ gives the displayed cone.

**Pressure and decay.** At $T-t\le r^\nu/8$, a cap of mass above $\epsilon r^\kappa$ forces [polynomial control of the pressure](../FengWangKac/BoltzmannAdaptiveControl.lean) at its center. For large pressure, [choose the localization width](../FengWangKac/BoltzmannAdaptiveWidth.lean) as a power of one plus the pressure. The upper drift remains bounded, while a [single tail estimate](../FengWangKac/BoltzmannAdaptiveGood.lean) gives strong damping at good times. The tail level is a small multiple of $r^{\kappa-3}$, so its time integral is controlled by the mean at an [enlarged radius](../FengWangKac/BoltzmannAdaptiveRescale.lean). An [integrated comparison](../FengWangKac/BoltzmannAdaptiveBarrier.lean) bounds the total cost of the exceptional times. The [dilation step](../FengWangKac/BoltzmannAdaptiveDilation.lean) uses only coarser ball bounds during the longer backward interval. This yields [uniform weighted vanishing](../FengWangKac/BoltzmannAdaptiveWeighted.lean) for every $j>0$,

$$
 \lim_{r\downarrow0}\sup_{T-r^\nu/8\le t\le T}\sup_y
 r^{-\kappa}\langle y\rangle^{3j}\int_{\overline B(y,r)}u_t(v)\,dv=0 .
$$

The [global and particle consequences](../FengWangKac/BoltzmannAdaptiveMeanGlobal.lean) require the finite mean at every positive time for the classical solution with the quantitative conclusions. For uniform entropic chaos the condition need only be checked at times preceded by pointwise entropic chaos on $[0,T]$. A proof of finiteness for every admissible datum remains open.

### Testing one density height and one ball radius at a time

Let $1<p<\infty$, $1<Q<\infty$, $q=Q/p$, and
$$
 \kappa=-\gamma-\nu>2,\qquad
 \lambda=3-(3-\kappa)p+\nu/q\in[0,3].
$$
For the viscosity limit $u$, [MassWindows.criterion](../FengWangKac/BoltzmannMassWindowsRange.lean)
characterizes regularity at $T>0$ by a finite bound on some interval
$(s,T)$, $0\le s<T$, of the form
$$
 \sup_{R,M,A>0} A^q
 \left|\left\{t\in(s,T):\ \exists x,\quad
 M^p|\{u_t>M\}\cap B_R(x)|> A R^\lambda\right\}\right|<\infty .
$$
Both the radius and the density height are fixed before the outer time
measure is taken. Centers can vary. A weak $L^Q$ time bound on the
spatial weak Morrey quasi-norm suffices, since that condition also
allows $R$ and $M$ to vary with time. The displayed criterion still
applies when $Q\le p$, including $q<1$.

To prove sufficiency choose $1<p'<p$. If the integral of $(u_t-M)_+$
over a ball exceeds $C_{p'} A R^\lambda M^{1-p}$, the
[dyadic layer estimate](../FengWangKac/BoltzmannMixedDensityLayers.lean)
gives a violation at some height $2^i M$ with threshold $A\,2^{i(p-p')}$.
The costs sum because $\sum_{i\ge0}2^{-i(p-p')q}<\infty$.
This gives [the same weak time estimate for the excess](../FengWangKac/BoltzmannMixedDensityTail.lean).
The scaling identity
$\lambda+(\kappa-3)(1-p)=\kappa+\nu/q$ now yields the following estimates.

* With $M$ a fixed multiple of $K r^{\kappa-3}$, the time when the mass
  of some radius-$r$ ball exceeds $K r^\kappa/2$ is $O(K^{-Q}r^\nu)$.
  For $K$ large this [excludes persistence](../FengWangKac/BoltzmannMixedDensityExclusion.lean)
  over a full interval of length $d r^\nu/K$. It gives critical mass
  growth after any positive delay.
* The [critical mass theorem](../FengWangKac/BoltzmannLandingRegular.lean)
  now gives regularity on the entire stated range of $\lambda$.
  Conversely, a bounded density gives the required estimate by
  [ball volume at small radii and unit mass at large radii](../FengWangKac/BoltzmannMassWindowsDensity.lean).
* An earlier argument for $\lambda<2$ uses an additional estimate.
  Take $M=\delta r^{\kappa-3}$ and $R=2Jr$. The times when the excess
  over some such ball exceeds $\eta J^2r^\kappa$ have
  [measure](../FengWangKac/BoltzmannMixedDensityOften.lean)
  $O_{\delta,\eta}(J^{-(2-\lambda)q}r^\nu)$.
  This supplies the positive fraction of good times in the pressure argument.

The [global equivalence and time-uniform chaos theorem](../FengWangKac/BoltzmannMassWindowsRange.lean)
use the same data and spherical hypotheses as the other continuation theorems.
For chaos, the exponents may depend on the endpoint of the interval with
pointwise entropic chaos. The mass step still requires $Q>1$.

### Finite weak time bounds for local Fisher energy

Fix $T>0$, $1<q<\infty$, $\kappa=-\gamma-\nu>2$ and $\sigma=\kappa-2$.
For a viscosity limit $u$ put $G_t=2\nabla\sqrt{u_t}$. The
[finite bound criterion](../FengWangKac/BoltzmannFisherRateCriterion.lean)
says that regularity at $T$ is equivalent to the existence of $0\le s<T$ with
$$
 \sup_{r,\lambda>0}\lambda^q
 \left|\left\{t\in(s,T):\ \exists x,\ \int_{B_{4r}(x)}|G_t|^2
                 >\lambda r^{\sigma+\nu/q}\right\}\right|<\infty.
$$
The radius is fixed before taking the time distribution. Centers may
depend on time. Any finite bound suffices. For $q=1$ the
[vanishing test](../FengWangKac/BoltzmannLocalFisherMixedCriterion.lean)
below remains available.

There is also an equivalent criterion for the translation increments
$D_t(x,R,z)=\int_{B_R(x)}|\sqrt{u_t(v-z)}-\sqrt{u_t(v)}|^2\,dv$.
For $\sigma+\nu/q<\alpha\le 2$, require one $X<\infty$ such that for all
$r,\lambda>0$ and $H\ge1$,
$$
 \lambda^q\left|\left\{t\in(s,T):\ \exists x,\ |z|\le r,\
           D_t(x,Hr,z)>\lambda r^\kappa\right\}\right|
 \le X H^{(\kappa-\alpha)q+\nu}r^\nu .
$$
Here the existential quantifier ranges over both $x$ and $z$.
[Local translation control](../FengWangKac/BoltzmannFisherRateControl.lean)
gives $\alpha=2$ from the Fisher bound. The reverse implication to
regularity uses three steps.

1. **Uniform mass growth.** Work after any positive delay from $s$.
   Suppose that a cap of radius $r$ exceeds $K r^\kappa$ while caps at
   all radii $R\ge 2r$ remain below $K R^\kappa$ on a slightly longer
   time interval. The [cap differential inequality](../FengWangKac/BoltzmannFisherRatePropagation.lean)
   keeps the maximum above $K r^\kappa/2$ for the preceding $d r^\nu/K$
   units of time, with $d$ independent of $K$. At a fixed larger radius
   $Jr$, $1024J^\kappa\le J^3$, the
   [translation alternative](../FengWangKac/BoltzmannFisherRatePulse.lean)
   then gives an increment exceeding $K r^\kappa/8$. Hence
   $d K^{q-1}\le X J^\nu(8J^\kappa)^q$. This rules out arbitrarily large
   $K$ because $q>1$. [Descent in radius](../FengWangKac/BoltzmannFisherRateMass.lean)
   yields a uniform ball mass bound $K_0 r^\kappa$.
2. **Times of small excess.** Fix $\delta,\eta>0$. Average over shifts of
   size at most $Hr$, choosing $H$ large enough using $K_0$.
   On the [bounded slabs](#a-spatial-criterion-on-bounded-slabs) of aspect
   ratio $J=HL/2$, the excess above $\delta r^{\kappa-3}$ then has mass at most
   $\eta J^2 r^\kappa$ simultaneously for all centers and directions outside
   a [time set of measure](../FengWangKac/BoltzmannFisherRateOften.lean)
   $O(L^{(\kappa-\alpha)q+\nu-2q}r^\nu)$. The exponent of $L$ is negative.
   The [regularity theorem](../FengWangKac/BoltzmannFisherRateRegular.lean)
   only needs a positive fraction of good times in every backward interval
   of length $d r^\nu$ for small $r$. The fraction and the aspect ratio
   can depend on $d,\delta,\eta$.
3. **Pressure and intermittent dissipation.** At a terminal cap centered at
   $y$ and time $t$, write $Z^\nu=1+P_r(t,y)$, with
   $P_r(t,y)=\int\max(r,|v-y|)^{-\kappa}u_t(v)\,dv$. Follow a weighted
   maximum of caps with localization radius $Z^3 r$. Whenever its value is
   at least $\varepsilon r^\kappa$, its center is within $O(Z^3 r)$ of $y$.
   The [spatial comparison](../FengWangKac/BoltzmannAdaptiveFocusScale.lean)
   costs $O(Z^{\nu/2})$ in pressure. For a distant partner at distance
   $\rho$, [truncate the aperture parameter](../FengWangKac/BoltzmannAdaptiveFocusDiscount.lean)
   at $\min(Z,(\rho/r)^{1/6})$. After summation the pressure contribution
   to the upper bound on the derivative in units of $r^{\kappa-\nu}$ is
   $O(Z^{-\nu}P_r)$, hence uniformly bounded.
   This fixes a backward duration **before** choosing the slab aspect ratio.
   On the good fraction of this interval the
   [negative derivative bound](../FengWangKac/BoltzmannAdaptiveFocusPoint.lean)
   becomes arbitrarily strong as $Z$ increases. [Integration](../FengWangKac/BoltzmannAdaptiveFocusTerminal.lean)
   gives a uniform [pressure bound at high caps](../FengWangKac/BoltzmannFisherRatePressure.lean).
   The existing interior estimate then rules out such caps on bounded velocity sets
   at sufficiently small radii.

Under the data and angular hypotheses,
[FisherRate.global_iff and FisherRate.uniform_chaos](../FengWangKac/BoltzmannFisherRateGlobal.lean)
give the global classical conclusion with the quantitative estimates and the
time-uniform entropy conclusion, respectively. For the latter, one needs
a finite bound only at endpoints of intervals with pointwise entropic chaos,
and $q>1$ may vary with the endpoint. Obtaining the spatial decay needed
for this bound from unrestricted strictly supercritical data remains open.

### Local Fisher information at the critical scale

Let $u$ be any viscosity limit in the strictly supercritical range.
Set $\kappa=-\gamma-\nu$, $\sigma=\kappa-2>0$, and $A=-\gamma-2=\sigma+\nu<1$.
The [canonical vector field](../FengWangKac/BoltzmannHSLqCanonical.lean)
$G_t=2\nabla\sqrt{u_t}$ is defined in the weak sense at **every** nonnegative
time. Write
$$
 F_t(x,R)=\int_{B_R(x)}|G_t(v)|^2\,dv,\qquad
 D_t(x,R,z)=\int_{B_R(x)}|\sqrt{u_t(v-z)}-\sqrt{u_t(v)}|^2\,dv.
$$
For $T>0$ each of the following tests is equivalent to regularity at $T$.
All balls are closed. In the time distribution formulas one may use outer
Lebesgue measure, as in the Lean statements.

1. [Uniform local Fisher bound](../FengWangKac/BoltzmannLocalFisherPhysicalUniform.lean).
   There are $0\le s<T$ and a finite $X$ such that for almost every
   $t\in(s,T]$, simultaneously for every $x$ and $R>0$,
   $F_t(x,R)\le X R^\sigma$. The size of $X$ is unrestricted.
2. [Mixed weak time test](../FengWangKac/BoltzmannLocalFisherMixedCriterion.lean).
   Fix any $1\le q<\infty$ and put $a=\sigma+\nu/q$. For each
   $\varepsilon>0$ one can choose $0\le s<T$ such that
   $$
   \sup_{r,\lambda>0}\lambda^q
     \left|\{t\in(s,T):\ \exists x,\ F_t(x,4r)>\lambda r^a\}\right|
      \le\varepsilon .
   $$
   The radius is fixed before measuring the set of times. The center may
   vary with time. The same left interval works for every radius and height.
3. [Angular windows](../FengWangKac/BoltzmannLocalFisherPhysical.lean).
   Fix any $H>0$ and put $W_r=(T-Hr^\nu,T)$. Then
   $$
   \lim_{r\downarrow0} r^{-A}\sup_{\lambda>0}\lambda
     \left|\{t\in W_r:\ \exists x,\ F_t(x,4r)>\lambda\}\right|=0 .
   $$
   One may instead test [the squared translation difference](../FengWangKac/BoltzmannLocalFisherWeakCriterion.lean)
   on $W_r$, replacing $F_t(x,4r)$ by $\sup_{|z|\le r}D_t(x,r,z)$ and $A$ by $A+2=-\gamma$.
4. [Fractional translations](../FengWangKac/BoltzmannLocalFisherCriterion.lean).
   For any fixed $\sigma<\alpha\le2$, there exist $0\le s<T$ and a finite
   $X$ such that for almost every $t\in(s,T]$, all $R>0$, all $x$ and
   $|z|\le R$, one has $D_t(x,R,z)\le X R^{\kappa-\alpha}|z|^\alpha$.

The [mixed criterion](../FengWangKac/BoltzmannLocalFisherMixed.lean) implies
the angular window test with $H=1$. Split the threshold at $\delta r^\sigma$.
Below that level use the duration $r^\nu$. Above it, take
$\varepsilon=\delta^q$ and use
$(\delta r^\sigma)^{q-1}\le\lambda^{q-1}$.
The powers cancel by $(a-\sigma)q=\nu$.

**Passage between weak and smooth gradients.** At any time, including a
possible singular time, the [local translation inequality](../FengWangKac/BoltzmannLocalFisherPhysicalShift.lean) gives
$$
 D_t(x,r,z)\le |z|^2F_t(x,4r),\qquad |z|\le r.
$$
Mollify the square root, differentiate using its distributional identity,
and [bound the squared derivative](../FengWangKac/BoltzmannLocalFisherJensen.lean)
by the convolution of $|G_t|^2$. For a kernel supported in $B_r(0)$,
[integration on the doubled ball](../FengWangKac/BoltzmannLocalFisherSmoothEnergy.lean)
costs at most $F_t(x,4r)$. Integrate along the line segment and use Fatou's
lemma at almost every pair of translated points. Conversely, at regular
times the approximations have [a uniform Hessian bound](../FengWangKac/BoltzmannLocalFisherRegular.lean)
on a closed left neighborhood. Positivity and
[Taylor's inequality](../FengWangKac/BoltzmannLocalFisherHessian.lean)
control the square-root gradient without a common lower bound at infinity.
[Local lower semicontinuity](../FengWangKac/BoltzmannLocalFisherPhysicalLimit.lean)
uses weak convergence after multiplication by the ball indicator.

**The spatial iteration.** Under test 4, average over shifts and use the
[local excess bound](../FengWangKac/BoltzmannLocalFisherAverage.lean).
If all balls of radius $h$ have mean density at most $M/2$, the mass
of $(u_t-M)_+$ on $B_R(x)$ is at most $2X R^{\kappa-\alpha}h^\alpha$
for $h\le R$. Starting from unit total mass, a
[descent in radius](../FengWangKac/BoltzmannLocalFisherMass.lean)
first gives $\int_{B_r(x)}u_t\le K r^\kappa$. Fix $\delta>0$ and
choose $h=Lr$ with $L$ large enough for $M=\delta r^{\kappa-3}$.
Now set $R=2Jr$. The excess divided by $J^2r^\kappa$ is
$O(J^{\sigma-\alpha})$ for fixed $L$. This tends to zero and gives
[the bounded slab test](../FengWangKac/BoltzmannLocalFisherThin.lean).

**The time iteration.** Write $m_t(x,r)=\int_{B_r(x)}u_t$. For $J\ge2$,
$m_t(x,r)>\lambda$ implies
$$
 \sup_{|z|\le Jr}D_t(x,Jr,z)>\lambda/4
 \quad\text{or}\quad \sup_y m_t(y,Jr)>J^3\lambda/4 .
$$
The [alternative](../FengWangKac/BoltzmannLocalFisherAlternative.lean)
comes from cutting the density at $\lambda/(2|B_r|)$.
Let $M(r)$ denote the weak time $L^1$ size on $W_r$ of the largest
radius-$r$ mass, and $D(r)$ that of the largest translation difference
at radius $r$. Since $W_r\subset W_{Jr}$, the
[distribution inequality](../FengWangKac/BoltzmannLocalFisherWindows.lean)
reads
$$
 M(r)\le 4D(Jr)+4J^{-3}M(Jr).
$$
Take $p=-\gamma<j<3$, then $J$ so large that $4J^{p-3}\le1/2$
and $4J^{j-3}\le1$. If $D(r)=o(r^p)$, the
[iteration](../FengWangKac/BoltzmannLocalFisherDescent.lean) gives
$M(r)\le\delta r^p+B_\delta r^j$ for every $\delta>0$ at sufficiently
small radii. This proves the [unweighted ball criterion](../FengWangKac/BoltzmannFreeConeCriterion.lean).

**Approximation and particle statements.** An equivalent
[approximation test](../FengWangKac/BoltzmannLocalFisherApproximation.lean)
allows the uniform local bound on $\int_{B_R(x)}|\nabla\sqrt{f^{(i)}_t}|^2$
along arbitrarily large indices in the defining sequence. The indices may
depend on $t,x,R$. In the [weak time version](../FengWangKac/BoltzmannLocalFisherSpikes.lean)
count the times when one ball of radius $2r$ exceeds the threshold for
every sufficiently large index.

Under the data and angular assumptions, imposing the
[physical window criterion](../FengWangKac/BoltzmannLocalFisherPhysicalGlobal.lean)
or any [mixed test](../FengWangKac/BoltzmannLocalFisherMixedGlobal.lean) at
every $T>0$ is equivalent to a global classical representative with the
quantitative conclusions. For uniform entropic chaos one need only test
endpoints $T$ of intervals $[0,T]$ on which pointwise entropic chaos holds.
Failure would give such a $T$ where for every $H>0$ the limsup in test 3
is strictly positive. In fact
[LocalFisher.duration](../FengWangKac/BoltzmannLocalFisherDuration.lean)
gives a single threshold. For every $H>0$ there would be a fixed
$\delta>0$ and arbitrarily small $r>0$ with
$$
 I(f_0)\left|\{t\in W_r:\ \exists x,\ F_t(x,4r)>(\delta/H)r^\sigma\}\right|
 >\delta r^{\sigma+\nu}.
$$
Indeed any successful threshold in the weak time lower bound exceeds
$(\delta/H)r^\sigma$ by the window length, and is at most $I(f_0)$ by
global Fisher control.

The available total Fisher bound gives only $O(r^\nu)$
for the unnormalized weak time size. Test 3 requires $o(r^{\nu+\sigma})$.
Deriving this additional decay for unrestricted data remains open.

### Finite critical ball growth without symmetry

For every viscosity limit and $\kappa=-\gamma-\nu>2$,
[Landing.criterion](../FengWangKac/BoltzmannLandingRegular.lean)
proves that $T>0$ is regular if and only if some $s\in[0,T)$ and some
finite $K\ge1$ satisfy

$$
 m_t(y,r)=\int_{\overline B(y,r)}u_t(v)\,dv\le K r^\kappa
 \qquad(s\le t\le T,\ y\in\mathbb R^3,\ r>0).
$$

The constant can depend on $T$. There is no smallness, symmetry or
directional hypothesis. Under the datum and spherical assumptions,
[Landing.global_iff](../FengWangKac/BoltzmannLandingGlobal.lean) gives
the equivalence with classical continuation and the particle conclusions
when this test holds for all $T>0$. For uniform entropic chaos it suffices to
verify the test at the ends of intervals of pointwise entropic chaos.
Propagation of such a bound from arbitrary admissible data remains open.
The uniform Fisher estimate only gives exponent two.

**Mass decay above a pressure threshold.** Suppress the time index and put

$$
 P_R(y)=\int\max(R,|w-y|)^{-\kappa}u(w)\,dw,\qquad
 M_R(y)=\sup_{\rho\ge R}(R/\rho)^4 m(y,\rho).
$$

For any $s_0>s$ and $0<\alpha\le1/2$,
[Landing.profiles](../FengWangKac/BoltzmannLandingProfiles.lean)
gives $C>0$ and, for all sufficiently large $Z$, a finite $H_Z$ with

$$
 P_R(y)\ge H_Z\quad\Longrightarrow\quad
 m(y,R/(2Z))\le C Z^{-2(1-\alpha)} M_R(y)
 \qquad(t\in[s_0,T],\ R>0).
$$

The threshold may depend on $Z$, while $C$ is independent of $Z$.
The proof uses both signs of the collision increment.

1. At scale $r$ split the angular integral at a displacement comparable to $Jr$.
   For the large displacements a
   [comparison of arrival probabilities](../FengWangKac/BoltzmannLandingTransfer.lean)
   bounds the contribution into a fine cap by a multiple of $J^{-2}$
   times the contribution into a larger cap with a lower cutoff.
   The [larger arrival term](../FengWangKac/BoltzmannLandingPartner.lean)
   can be charged to a time derivative together with its own outgoing term.
   This retains the loss due to distant partners.
2. On a backward interval of length proportional to
   $R^\nu/(1+P_R(y))$, [pressure comparison](../FengWangKac/BoltzmannLandingWindow.lean)
   and a [backward mass bound](../FengWangKac/BoltzmannLandingBackward.lean)
   control the pressure in both directions and the earlier envelope by
   $64M_R(y)$ at the terminal time. Subtract a multiple of the coarse
   cap from the localized fine maximum. Above a fixed multiple of
   $M_R(y)/J^2$ the difference satisfies a
   [damping inequality](../FengWangKac/BoltzmannLandingDamping.lean).
   The [integrated estimate](../FengWangKac/BoltzmannLandingInstant.lean)
   pays for the initial term by exponential decay.
3. Set $J=Z^{1-\alpha}$ and $R=Zr$. The
   [choice of localization exponent and width](../FengWangKac/BoltzmannLandingTuning.lean)
   makes the contribution of centers beyond the comparison region at
   most $J^{-2}M_R(y)$. Raising $H_Z$ makes $R$ small enough that the
   backward interval stays after $s$.

**Summation over radii.** Take $\theta=1/(16Z)$. On
$R<|x-w|\le2R$ the bicone of aperture $\theta$ is covered by
[at most $17Z$ balls](../FengWangKac/BoltzmannLandingGrid.lean)
of radius $R/(2Z)$ with centers at distance at most $2R$ from $x$.
At each center $y$, $P_R(x)\le3^\kappa P_R(y)$ and $M_R(y)\le81M_R(x)$.
When $P_R(x)\ge3^\kappa H_Z$, the
[annular mass](../FengWangKac/BoltzmannLandingAnnulus.lean)
is thus at most $17\cdot81\, C Z^{-1+2\alpha}M_R(x)$.

To sum these estimates, put $W_R=R^{-\kappa} M_R(x)$ and
$D_R=P_R(x)+P_{2R}(x)-W_R/32$.
The [doubling inequality](../FengWangKac/BoltzmannLandingWeight.lean)
gives $W_R\le R^{-\kappa}m(x,2R)+W_{2R}/2$.
The [drop in pressure](../FengWangKac/BoltzmannLandingDrop.lean)
from $2R$ to $4R$ pays for $R^{-\kappa}m(x,2R)/16$. Hence
[$0\le D_R\le 2P_R(x)$ and $W_R\le32(D_R-D_{2R})$](../FengWangKac/BoltzmannLandingReserve.lean).
[Stop the sum](../FengWangKac/BoltzmannLandingSum.lean) at the first
radius below the pressure threshold or at radius at least $1/2$.
This incurs just one bounded remainder. Choosing $\alpha=(3-\kappa)/4$
gives $Z^{-1+2\alpha}=o(\theta^{\kappa-2})$, proving
[angular dispersion](../FengWangKac/BoltzmannLandingCones.lean)
on the shorter interval. The angular pressure criterion below finishes
the proof.

### Spherically symmetric initial data at critical ball growth

Fix any center $o$ and assume $f(v)=\rho(|v-o|)$ almost everywhere. For any strictly supercritical exponent and every viscosity limit, [RadialPressure.radial_iff](../FengWangKac/BoltzmannRadialPressureRegular.lean) proves local boundedness at $T>0$ is equivalent to the existence of $0\le s<T$ and finite $K$ such that

$$
\int_{B(x,r)} u_t(v)\,dv \le K r^\kappa
\qquad (s\le t\le T,\ x\in\mathbb R^3,\ r>0).
$$

Here $K$ may depend on $T$. There is no smallness or vanishing condition. [RadialPressure.global_iff and uniform_chaos](../FengWangKac/BoltzmannRadialPressureGlobal.lean) give classical continuation and time-uniform entropic chaos under the datum and sphere hypotheses. The latter implication only needs this estimate at endpoints of intervals of pointwise chaos. Propagation of an arbitrary finite critical mass constant from the initial datum remains open.

The [equivariance proof](../FengWangKac/BoltzmannRadialPressureOperator.lean) transports the incoming direction, the reflected pair and the full collision rate. [Path uniqueness](../FengWangKac/BoltzmannRadialPressureEvolution.lean) transfers each orthogonal symmetry of the datum through all regularized evolutions to the limit. The exceptional null set in velocity can depend on the transformation.

More generally, on a terminal interval, the [geometric estimate](../FengWangKac/BoltzmannRadialPressureSum.lean) applies whenever at almost every time there is a center $o$ such that $u_t(o+O(v-o))\le D u_t(v)$ almost everywhere for every orthogonal $O$, with one finite constant $D>0$. On $r<|x-v|\le2r$, if $|x-o|\le r/4$ or $|x-o|\ge4r$, [disjoint rotated copies](../FengWangKac/BoltzmannRadialPressurePacking.lean) of a narrow bicone fit inside $r/2<|x-v|\le4r$. This gives a factor proportional to $\theta$ in the mass bound. A [bounded correction](../FengWangKac/BoltzmannRadialPressureToll.lean) accounts for the remaining annuli. For $c=65536 D 4^\kappa$ and $0<\theta\le 1/65536$ the pressure satisfies

$$
G_{x,R}(C_\theta(x,e))\le 3c\theta P_{x,R}
     +2^\kappa[1+(c\theta+32)K].
$$

Since $\kappa<3$, this implies the angular pressure test below.

### Angular concentration of the exterior pressure

Put $\kappa=-\gamma-\nu\in(2,3)$. At each time define the measure and its total mass by

$$
dG_{x,R}(w)={\bf1}_{|x-w|>R}|x-w|^{-\kappa}u_t(w)\,dw,\qquad
P_{x,R}=G_{x,R}(\mathbb R^3).
$$

For a unit vector $e$ put $C_\theta(x,e)=\{w:\sin\angle(e,x-w)\le\theta\}$, including both orientations of the line. [AngularPressure.criterion](../FengWangKac/BoltzmannAngularPressureCriterion.lean) proves that the viscosity limit is locally bounded at $T>0$ if and only if some $0\le s<T$ satisfies both conditions below.

* For all $t\in[s,T]$, all centers and all radii, $\int_{B(x,r)}u_t\le K r^\kappa$ with a common finite $K\ge1$.
* For every $\delta>0$ there is $a>0$ such that each $0<\theta\le a$ admits a finite $B_\theta\ge0$ with
  $G_{x,R}(C_\theta(x,e))\le \delta\theta^{\kappa-2}P_{x,R}+B_\theta$
  for every $R>0$, almost every $t\in(s,T]$ and every $x,e$. The exceptional time set may depend on $\theta,R$. The additive constant absorbs bounded pressures.

The proof retains the weight of each partner in the grazing gain. [The section estimate](../FengWangKac/BoltzmannAngularPressureRegular.lean) compares the gain with the loss if the mean mass in sections of thickness of order $r$ and transverse radius of order $Jr$ is small relative to $J^2r^\kappa$, up to a bounded pressure error. For the square of this mean, the volume of intersection of two sections involves a [truncated inverse sine](../FengWangKac/BoltzmannTransverseMassDirectional.lean). [Summation over angular scales](../FengWangKac/BoltzmannAngularPressureSeries.lean) bounds its integral at cutoff $b$ by

$$
\left(\frac{2}{a}+\frac{2^{\kappa-2}\delta}{1-2^{\kappa-3}} b^{\kappa-3}\right)P_{x,R}+B'(b).
$$

Choose $\delta$ small and then $J$ large with $b=3/(4J)$. [Normalization](../FengWangKac/BoltzmannAngularPressureScale.lean) absorbs $B'(b)$, and the [averaging argument](../FengWangKac/BoltzmannAngularPressureAverage.lean) gives the required small coefficient. Conversely, local boundedness gives ball growth of exponent three and a bounded exterior pressure by direct integration.

[AngularPressure.singular](../FengWangKac/BoltzmannAngularPressureFailure.lean) gives a necessary concentration if the first condition holds at a singular time. For some $\delta>0$ and arbitrarily small fixed $\theta$, arbitrarily high pressures must occur with more than a fraction $\delta\theta^{\kappa-2}$ in a bicone, on a set of times of positive measure. Each pressure threshold may have a different cutoff radius. Under the datum and sphere assumptions, testing at all positive times is equivalent to classical continuation with the stated conclusions. For uniform entropic chaos it suffices to test at endpoints of intervals of pointwise chaos. The dispersion proof above rules out this scenario once critical ball growth holds on a left neighborhood.

### A spatial criterion on bounded slabs

Let $\kappa=-\gamma-\nu>2$ and $P=3/(3-\kappa)$. Given a unit vector
$e$, a center $x$, an aspect ratio $J\ge1$ and $r>0$, write
$$
 S(x,e,J,r)=\{v: |v-x|\le 2Jr,\quad |e\cdot(v-x)|\le 2r\}.
$$
For any viscosity limit and $T>0$,
[RibbonPatch.plane_iff](../FengWangKac/BoltzmannRibbonPatchPlaneCriterion.lean)
characterizes regularity at $T$ by the following condition. There is
$0\le s<T$ such that for each $\eta>0$ one can choose $J\ge1$ so that
for every $r>0$, at almost every $t\in(s,T]$,

$$
 \sup_{x,e}\int_{S(x,e,J,r)} u_t(v)\,dv\le\eta J^2 r^\kappa .
$$

The exceptional set of times may depend on $r$. The aspect ratio is
fixed before choosing $r$. There is no velocity weight. The
[equivalent excess criterion](../FengWangKac/BoltzmannRibbonPatchCriterion.lean)
replaces the density by $(u_t-\delta r^{\kappa-3})_+$, with $J$ now
chosen after $\delta,\eta>0$. Translating a half-ball gives
$|S|\le 504(4\pi/3)J^2r^3$, which pays for the discarded density.
Both statements give global equivalences on testing every $T>0$.
For time-uniform entropic chaos one may restrict the test to terminal
times of intervals on which pointwise entropic chaos holds.

**Critical weak Morrey bounds.** Fix any $P/3<p\le P$ and let
$\lambda=3-(3-\kappa)p\in[0,2)$. Another
[equivalent criterion](../FengWangKac/BoltzmannRibbonPatchWeakCriterion.lean)
is a finite bound of arbitrary size for
$$
 \operatorname*{ess\,sup}_{s<t<T}\ \sup_{x\in\mathbb R^3,\ R,M>0}
 R^{-\lambda} M^p |\{v\in B_R(x):u_t(v)>M\}|,
$$
where $x$ ranges over all velocities. The [global and chaos statements](../FengWangKac/BoltzmannRibbonPatchMorrey.lean)
allow the choice of $p$ and $s$ to depend on $T$. To prove sufficiency,
integrate the distribution on the ball of radius $2Jr$. Its contribution
to the normalized excess is bounded by a constant times
$\delta^{1-p}J^{\lambda-2}$. This tends to zero as $J$ grows.
The case $p=P/3$ is outside this argument.

**Grazing return estimate.** The return to a cap of radius $r$ from
distance $d=|x-w|$ in the angular band $(Jr/d,2Jr/d]$ costs at most
$512D(Jr/d)^{-\nu}J^{-2}$ per unit of returning mass.
The [latitude average](../FengWangKac/BoltzmannRibbonPatchAverage.lean)
gives one power of $J^{-1}$ in addition to the restriction on the polar
angle. For $d\ge J^2r$ the normal displacement is the squared length
of the shift divided by $d$. Thus [only the slab](../FengWangKac/BoltzmannRibbonPatchPlane.lean)
can contribute. This yields a strictly negative angular contribution
at a large cap. The [pressure argument](../FengWangKac/BoltzmannRibbonPatchPressure.lean)
implies decay at bounded velocities. The angular time window estimate
controls the remaining centers. Establishing the geometric condition
for unrestricted data is still open.

### A finite unweighted weak bound at the critical exponent

Assume $\gamma+\nu<-2$ and put $P=3/(3+\gamma+\nu)>3$. For every viscosity limit in the project and every $T>0$, [CriticalBand.criterion](../FengWangKac/BoltzmannCriticalBandEndpoint.lean) proves

$$
 \begin{aligned}
  &u\text{ is locally bounded at }T\\
  &\qquad\Longleftrightarrow\quad
  \exists\,s\in[0,T):\quad
  \sup_{s<t<T}\ \sup_{M\ge1} M^P\,|\{v:u_t(v)>M\}|<\infty .
 \end{aligned}
$$

There is no prescribed smallness, no velocity weight and no condition on the slice at $T$. The time supremum is essential to the statement. For the sufficient direction, [integrate the distribution function](../FengWangKac/BoltzmannCriticalBandDistribution.lean) and use continuity of the integral of $(u_t-M)_+$ to extend the resulting estimate to the closed interval. The necessity follows from the local upper bound and unit mass.

The main step is [CriticalBand.all_balls](../FengWangKac/BoltzmannCriticalBandAllBalls.lean). With $\kappa=-(\gamma+\nu)$, for every $s<\tau\le T$ and $j>0$ the bound above gives

$$
 \lim_{r\downarrow0}\ \sup_{\tau\le t\le T}\ \sup_y
 \langle y\rangle^{3j} r^{-\kappa}
 \int_{\overline B(y,r)}u_t(v)\,dv=0 .
$$

* **Bounded velocities.** At a cap above a fixed critical mass, the [pressure estimate](#pressure-at-a-cap-of-critical-mass) gives a uniform bound at the tested point. The [localized iteration](../FengWangKac/BoltzmannCriticalBandInterior.lean) needs only that value of the pressure. It compares two radii at one terminal time, using a short interval of backward control for the larger radius. Each successive high maximum consumes a fixed amount of a telescoping sum bounded by the terminal pressure. This yields [uniform decay on bounded sets](../FengWangKac/BoltzmannCriticalBandVanish.lean).
* **Large velocities.** The [pressure cost](../FengWangKac/BoltzmannCriticalBandPolynomial.lean) at a cap of relative mass $\lambda$ is at most $\lambda^{-\eta}$ for some finite $\eta$ and all sufficiently small $\lambda$. The delay and upper radius are independent of $\lambda$. Choose a small parameter $\rho$ with $\langle y\rangle=\rho^{-\theta}$ and take $\lambda=\rho^{\mu/\eta}$. The [choice of scales](../FengWangKac/BoltzmannCriticalBandFamily.lean) allows pressure of order $\rho^{-\mu}$ while preserving contraction. A [polynomial moment](../FengWangKac/BoltzmannCriticalBandBase.lean) controls the first radius, which is a fixed power of $\rho$, and every larger radius up to one. [Descending to smaller radii](../FengWangKac/BoltzmannCriticalBandDescend.lean) then gives the required decay. The velocity exponent $\theta$ is chosen small enough to absorb the factor $\rho^{-3j\theta}$.

Under the datum and angular gap hypotheses, [CriticalBand.global_iff and CriticalBand.uniform_chaos](../FengWangKac/BoltzmannCriticalBandGlobal.lean) connect this test to a global classical representative, the quantitative conclusions and uniform entropic chaos. For uniform chaos it suffices to verify the endpoint condition at times $T$ for which pointwise entropic chaos holds throughout $[0,T]$. The existence of a finite critical bound for general strictly supercritical data remains open.

### Pressure at a cap of critical mass

Let $\kappa=-(\gamma+\nu)\in[2,3)$ and $P=3/(3-\kappa)$. For a viscosity limit and $0\le s<\tau\le T$, assume

$$
  \int (u_t-M)_+\,dv\le X M^{1-P}\qquad (s\le t\le T,\ M>0).
$$

The constant $X$ can be arbitrarily large. Define

$$
 Z_r(t,y)=\int(1-|v-y|^2/r^2)_+ u_t(v)\,dv,\qquad
 \mathcal P_r(t,y)=\int\max(r,|v-y|)^{-\kappa}u_t(v)\,dv .
$$

[CriticalBand.high](../FengWangKac/BoltzmannCriticalBandHigh.lean) proves that for each $\epsilon>0$ there are $a>0$ and $B<\infty$ such that

$$
 \tau\le t\le T,\quad 0<r\le a,\quad Z_r(t,y)>\epsilon r^\kappa
 \quad\Longrightarrow\quad \mathcal P_r(t,y)\le B
$$

for every velocity $y$. The distribution bound is an extra hypothesis. The uniform Fisher bound alone supplies an $L^3$ estimate, whereas $P>3$ in the strictly supercritical range.

The proof has three parts.

1. Fix the center $x$ of a high cap and a distant collision partner $w$. Put $d=|x-w|$, $s'=Jr/d$ and restrict the deflection angle to $(s',2s']$. For each velocity in the translated cap integral, the angles permitting a return have [length at most $32r/d$](../FengWangKac/BoltzmannCriticalBandHit.lean). Split the density at $\delta r^{\kappa-3}$. After dividing by $(s')^{-\nu}r^\kappa$, the incoming contribution is bounded by a constant times $\delta+X\delta^{1-P}/J$. Choose $\delta$ small and then $J$ large. This gives [strict net loss](../FengWangKac/BoltzmannCriticalBandNet.lean) for every distant partner.
2. Let $V_r(t,y)$ be the maximum of $Z_r(t,x)(1+|x-y|^2/(Qr)^2)^{-n}$ over $x$, with $n\ge3$. Integrating the preceding inequality, estimating the other angles and accounting for the displacement of the maximizing point give [a differential inequality](../FengWangKac/BoltzmannCriticalBandEvolution.lean). For suitable $Q\ge1$, $d_0>0$ and $A$, at almost every time with $V_r\ge\epsilon r^\kappa$ one has

   $$
   r^\nu\partial_t V_r+d_0\mathcal P_r(t,y)r^\kappa\le A r^\kappa .
   $$

3. The critical ball estimate $\int_{\overline B(y,r)}u_t\le K r^\kappa$ alone gives [two-sided time comparison](../FengWangKac/BoltzmannCriticalBandWindow.lean) of $1+\mathcal P_r$ at the same center for $|t-t'|\le c r^\nu$. The proof estimates absolute variation of the localized maxima, then sums over dyadic scales with time factors $2^{-j\nu}$. If pressure at the final time were too large, the negative term would force the maximum below threshold during that interval. A separate [spatial estimate](../FengWangKac/BoltzmannCriticalBandSpatial.lean) bounds the pressure at $|x-y|\le Rr$, $R\ge1$, by $2^\kappa\mathcal P_r(t,y)+C_\alpha K R^\alpha$ for every $\alpha>0$.

### Summability on nested time intervals

Let $r_i=2^{-i}$ and fix $H>0$. For a viscosity limit in the strictly
supercritical range define
$$
 b_i(T,H)=\int_{\max(0,T-Hr_i^\nu)}^T r_i^\gamma
  \sup_x\left(\langle x\rangle^{9/\nu}
       \int_{\overline B(x,r_i)} u_t(v)\,dv\right)\,dt .
$$
The supremum permits a different center at every time and scale.
[Accumulated.criterion and summable_iff](../FengWangKac/BoltzmannAccumulatedGlobal.lean)
give a constant $\delta>0$ independent of $T>0$ and a dichotomy.

* At a regular time the series $\sum_i b_i(T,H)$ converges.
* At every singular time $\sum_{i<n} b_i(T,H)>\delta n$ for all
  sufficiently large $n$.

Thus a bound by $\delta n$ along any unbounded subsequence suffices.
This allows exceptional scales as well as short bursts within individual
windows. Testing all positive times is equivalent to classical continuation
with the particle conclusions. If uniform entropic chaos fails, one time
$T>0$ with entropy chaos throughout $[0,T]$ must obey the second alternative
for every $H>0$, with the threshold allowed to depend on $H$.
The upper bound for general data remains open.

**Proof.** At a regular time use the small ball estimate with any
$\kappa'\in(-\gamma,3)$ in place of $\kappa$. Taking the midpoint gives a
[summable geometric bound](../FengWangKac/BoltzmannAccumulatedRegular.lean)
$T r_i^{(3+\gamma)/2}$ on the tail of the series. In the converse direction
one must control high density levels together. For a lower radius cutoff
$r_n$, construct a continuous $F\ge0$ which dominates both
$$
 \sup_x\int \max(r,|v-x|)^\gamma u_t(v)\,dv,\qquad
 r^\gamma\sup_x\langle x\rangle^{9/\nu}
      \int_{\overline B(x,r)}u_t(v)\,dv
$$
when $r_n\le r\le1$ and $T-Lr^\nu<t<T$, $t\ge0$. Here $L>0$ is fixed by
the level comparison. Each weighted supremum is continuous by
[interpolating the mass difference with a higher moment](../FengWangKac/BoltzmannAccumulatedContinuous.lean).
Multiplying the integrands of $b_i$ by continuous cutoffs and summing
[over successive shells](../FengWangKac/BoltzmannAccumulatedSum.lean)
gives the [integral bound](../FengWangKac/BoltzmannAccumulatedIntegral.lean)
$$
 \int_0^T F(t)\,dt\le T+2^{-\gamma}\sum_{i<n}b_i(T,2L).
$$

Set $h=3+\gamma+\nu$, $P=3/h$, and $Q=P+3$. In the high level argument
use the [same factor](../FengWangKac/BoltzmannAccumulatedBudget.lean)
$Z(t)=X\exp(K\int_0^t F)$ at every level $M$ with corresponding radius
$r=(\eta/M)^{1/h}\ge r_n$. The derivative of $Z$ pays for the excess
growth when $F$ is large. At a possible first contact the
[flux estimate](../FengWangKac/BoltzmannAccumulatedAbsorb.lean) forces
$F$ small enough for the angular escape argument. This yields the
[iterated tail bound](../FengWangKac/BoltzmannAccumulatedIteration.lean)
$Z(t)M^{1-Q}$ on the required late interval.
For $d( P\nu/3)>-2-\gamma$ as chosen in
[the comparison](../FengWangKac/BoltzmannAccumulatedRoute.lean),
put $\log U=nh\log(2)/(2d)$. For large $n$, $r_n$ reaches all the way
to $M=U^d$. A sufficiently small scale average gives $K\int_0^T F\le\log U$.
For $U\le M<U^d$ the resulting loss $XU$ is absorbed by the spare powers
of $M$ in the critical time average test.
Finally [shifting the indices](../FengWangKac/BoltzmannAccumulatedShift.lean)
by $p$ with $2Lr_p^\nu\le H$ costs only a fixed prefix and a factor
$r_p^\gamma$. This allows any prescribed $H>0$.

### Time averages at the critical scale

Keep $P=3/(3+\gamma+\nu)$ and $e=P\nu/3$, and fix any $c>0$. [CriticalWindow.criterion](../FengWangKac/BoltzmannCriticalWindowMean.lean) gives $\eta>0$ independent of $T>0$ for which regularity at $T$ is equivalent to

$$
 \int_{T-cM^{-e}}^T E_M(t,V)\,dt
 \le \eta V^{-9/\nu} M^{1-P-e}
 \quad\text{for every sufficiently large } M \text{ and every } V\ge1.
$$

This uses the exact time exponent $e$. It allows exceptional times, at the cost of a stronger velocity weight. The constant $\eta$ can depend on $c$. In Lean the negative-time extension of the integrand is constant at the initial value. All relevant windows lie in positive time once $M$ is large.

The [sparse version](../FengWangKac/BoltzmannCriticalWindowSparse.lean) fixes any $d$ such that $de>-2-\gamma$. For a suitable $\eta>0$, regularity at $T$ is equivalent to the same estimate for

$$
 R\le M<R^d,\qquad 1\le V<M^\varepsilon
$$

for some $\varepsilon>0$ and **arbitrarily large** $R$. The sequence of starting scales may depend on $T$ and may have arbitrarily large gaps. At a singular time, for each $\varepsilon>0$ every sufficiently large $R$ must give a violation somewhere in that range. The [global theorem and particle implication](../FengWangKac/BoltzmannCriticalWindowGlobal.lean) use the same quantifiers as for the volume criterion. In particular, if uniform entropic chaos fails then there is a single $T>0$ with pointwise entropic chaos on $[0,T]$ at which this concentration is necessary for every admissible $c,d$. The estimates proved so far leave this possibility open.

#### Why one velocity threshold per density level suffices

Take $\theta=1+\gamma/3$. Choose $P<Q<1/\theta$ with $Q-3<d(Q-P)$, possible precisely under the stated condition on $d$. A bound on $\int u_t^3$ initializes the iteration for levels up to $R$ with $X=B R^{Q-3}$, $B$ fixed. At level $M$, put

$$
 Y=XM^{1-Q},\qquad z=XM^{P-Q},\qquad
 V=\max(1,(\delta/z)^{\nu/9}),\qquad
 J=K\max(1,z^\theta)M^e .
$$

The cap estimate from the preceding level is bounded by $J$. Increase $K$ so that the time between $s=T-cM^{-e}$ and $T-c(2M)^{-e}$ suffices for the [descent step](../FengWangKac/BoltzmannCriticalWindowClock.lean). The [normalization](../FengWangKac/BoltzmannCriticalWindowNormalization.lean) gives $\max(1,z^\theta)\delta V^{-9/\nu}\le z$ for $0<\delta\le1$. Hence the time test at just this $V$ bounds $C_Q J\int_s^T E_M(t,V)\,dt$ by $Y/2$ for $\eta$ small enough, where $C_Q=32\beta_2(2^Q+1)$ and $\beta_2$ is the angular second moment.

If the bound $E_M(\tau,1)\le Y$ fails at some $\tau\in[T-c(2M)^{-e},T)$, compare the total excess on $[s,\tau]$ to

$$
 Z(t)=Y/2+\beta_2 JY(\tau-t)+ C_Q J\int_s^t E_M(y,V)\,dy .
$$

At [first contact](../FengWangKac/BoltzmannCriticalWindowDescent.lean) the total excess is at least $Y/2$. The collision inequality and nonnegativity of the escaping flux force the [exterior excess below $Y/4$](../FengWangKac/BoltzmannCriticalWindowContact.lean). This excludes $V=1$. Thus $z<\delta$, and at $r=L z^{1/3}M^{-P/3}$ the factor $V^{-3}r^{-\nu}$ equals $L^{-\nu}\delta^{-\nu/3}M^e$. This [excludes contact](../FengWangKac/BoltzmannCriticalWindowExclusion.lean) for sufficiently small $\delta$. Iteration and continuity at $T$ again give exponent $Q$.

For $M\ge R^d$, the choice of $Q$ gives $z\le B M^{(Q-3)/d+P-Q}$ with strictly negative exponent. The [selected cutoff](../FengWangKac/BoltzmannCriticalWindowRange.lean) is then at least a fixed positive power of $M$, so the [weighted cubic bounds](../FengWangKac/BoltzmannCriticalWindowRemote.lean) give the required time integral automatically.

### An integral constraint on Type II concentration

Let $0<\nu<A=-2-\gamma<1$, $\kappa=2+A-\nu$, $\sigma=\kappa-2$, and $\rho=1-A$. Put $H(t)=\max(1,\|u_t\|_\infty)$ and [define its reciprocal](../FengWangKac/BoltzmannPeakSeriesReciprocal.lean) to be zero at unbounded slices. The [Dini estimate](../FengWangKac/BoltzmannPeakSeriesDini.lean) gives $d>0$ and $K<\infty$, independent of the singular time $T$, such that
$$
 \int_{\max(0,T-d)}^T
 \left(\frac{1}{(T-t)H(t)^A}\right)^{1/\rho}
 \frac{dt}{T-t}\le K .
$$
At every regular $T>0$ this integral [diverges on every left neighborhood](../FengWangKac/BoltzmannPeakSeriesDetection.lean). No assumption on the measure of the singular set is needed.

**Summing over centers and scales.** For $r_i=2^{-i}$ define
$$
 B_i(T)=1+\sup_x\int\frac{u_T(v)}{\max(r_i,|v-x|)^\kappa}\,dv,
 \qquad X_i(T)=r_i^{\kappa-2}B_i(T).
$$
Then [the sum of the $X_i(T)$](../FengWangKac/BoltzmannPeakSeriesUniform.lean) is at most $C_\kappa(1+I(f_0))$ for every $T\ge0$. The centers may be chosen independently for every index. On each regular approximation $g$, integrate by parts using the vector fields
$$
 V_i(v)=r_i^{\kappa-2}\frac{v-x_i}{(r_i^2+|v-x_i|^2)^{\kappa/2}} .
$$
The divergence dominates $3-\kappa$ times the scalar kernel. Set $z=|\nabla\log g(v)|$. After absorbing half of this bound, the [remaining error](../FengWangKac/BoltzmannPeakSeriesPointwise.lean) is at most
$$
 C_\kappa g(v) z\min\{r_i^{-1}, z^{\kappa-1}r_i^{\kappa-2}\}.
$$
Summing the two geometric ranges on either side of $r_i z=1$ [bounds the total error](../FengWangKac/BoltzmannPeakSeriesDivergence.lean) by $C_\kappa g(v)z^2$. Pass to the limit in finite sums by Fatou's lemma and [select the centers](../FengWangKac/BoltzmannPeakSeriesLimit.lean) before increasing the number of scales.

**Time windows.** Suppress $T$ in $B_i,X_i$. For a fixed small $c>0$ set
$$
 D_i=c r_i^\nu/B_i,\qquad M_i=B_i r_i^{\kappa-3}.
$$
The [backward estimate](../FengWangKac/BoltzmannPeakSeriesPropagation.lean) keeps the truncated potential below $C B_i$ when $0\le T-t\le D_i$. Splitting the loss clipped at $2M_i$ at radius $r_i$ bounds it by $C B_i r_i^{-\nu}$. Hence a height at most $M_i$ in this window [forces a terminal height at most $2M_i$](../FengWangKac/BoltzmannPeakSeriesClock.lean). If $T$ is singular, every preceding height in the window exceeds $M_i$. Since $D_{i+1}\ge D_i/8$ and $D_i\to0$, the intervals $D_i/8\le T-t\le D_i$ [cover a common left neighborhood](../FengWangKac/BoltzmannPeakSeriesAnnuli.lean) restricted to positive times. There
$$
 ((T-t)H(t)^A)^{-1/\rho}\le (8/c)^{1/\rho}X_i .
$$
The sum bound proves the Dini estimate.

**A higher logarithmic power.** At every singular $T$, [for every $0\le s<T$](../FengWangKac/BoltzmannPeakSeriesAsymptotic.lean),
$$
 \lim_{n\to\infty}\frac{1}{n^{2-A}}
 \int_s^T\min\{H(t)^A,2^{nA}\}\,dt=+\infty .
$$
Indeed, let $\tau=T-t$, $q=A\log(2)/2$, and $Y_n=\min\{H^A,2^{nA}\}$. For any $\lambda>0$ take $L=\lambda n$. When $\tau\ge e^{-qn}$ and $n$ is sufficiently large, $\tau 2^{nA}\ge L^\rho$. According as $\tau Y_n$ is above or below $L^\rho$, [one of the two terms on the right suffices](../FengWangKac/BoltzmannPeakSeriesClipping.lean) in
$$
 \tau^{-1}\le L^{-\rho}Y_n+L(\tau H^A)^{-1/\rho}\tau^{-1}.
$$
Choose a short left interval on which the Dini integral is below $q/(4\lambda)$. [Integration](../FengWangKac/BoltzmannPeakSeriesLogIntegral.lean) from $\tau=e^{-qn}$ to the length of that interval gives a lower bound $(q/4)\lambda^\rho n^{1+\rho}$ for the integral of $Y_n$ for all large $n$. Now let $\lambda$ increase.

The [global criterion](../FengWangKac/BoltzmannPeakSeriesCriteria.lean) is an $O(n^{2-A})$ bound on any unbounded subsequence for one left interval at each positive $T$. For uniform entropic chaos it suffices to test times up to which pointwise entropic chaos holds. Proving this bound under the original hypotheses alone is open.

### Left integral of the collision potential

For $s<T$ suppose $Z\ge0$ belongs to $L^1((s,T])$ and
$$
 \int |v-x|^\gamma u_t(v)\,dv\le Z(t)
 \qquad\text{for almost every }t\in(s,T]\text{ and all }x.
$$
[IntegralLoss.smoothing](../FengWangKac/BoltzmannIntegralLossSmoothing.lean) gives a common essential bound on each $[s+d,T]$ with $d>0$. The hypothesis allows divergence of $Z$ at both endpoints. For $\sigma\ge0$, existence of such an $s\in[0,T)$ and $Z$ is equivalent to regularity at $T$. Requiring the test at every positive time, or on every $(0,T]$, is [equivalent to global classical continuation with the quantitative estimates](../FengWangKac/BoltzmannIntegralLossGlobal.lean) and yields uniform entropic chaos.

To see why a time integral suffices, use the [moving multiplier](../FengWangKac/BoltzmannIntegralLossPrimitive.lean) $H(t)=1+4\beta_2\int_a^t Z$ on a short interval $[a,b]$ where $H\le2$. Multiply all the levels of the preceding iteration by $H$. At first contact of $E_{MH(t)}$ with a positive affine barrier of slope $-X$, let $V$ be the volume of the active set and $J$ the mass on that **frozen** set. Then $V>0$ and $J(t)-J(y)+X(t-y)>MV(H(t)-H(y))$ for earlier $y$ in the comparison interval. The [slope estimate](../FengWangKac/BoltzmannIntegralLossSlope.lean) bounds the potential at $t$ by $(J'(t)+X)/(4\beta_2 MV)$. Indeed, any larger bound holds on slices arbitrarily close to $t$ from the left, since failure throughout an interval would contradict that slope. [Strong continuity and Fatou's lemma](../FengWangKac/BoltzmannIntegralLossClosure.lean) pass it to the contact slice.

The [collision estimate at contact](../FengWangKac/BoltzmannIntegralLossContact.lean) now bounds the nonnegative second term by $2X$. The [iteration](../FengWangKac/BoltzmannIntegralLossIteration.lean) is uniform over these short intervals. Absolute continuity of the time integral gives a common admissible interval length on $[s,T]$. No estimate in this argument yet proves the required integrability for arbitrary data.

### Counting singular times by maximal ball masses

[CappedLoss.from_datum](../FengWangKac/BoltzmannCappedLossAlternative.lean) gives the following count for the **same** global Fisher solution and particle laws that satisfy the classical continuation alternative. If the initial classical branch ends at $T_*$, its endpoint belongs to the set $E$ of singular times. Both the normalized entropy and every fixed marginal error still converge uniformly to zero on $[0,T_*]$. On every $[0,s]$ with $0<s<T_*$ the [quantitative estimate](../FengWangKac/BoltzmannFiniteRate.lean) bounds the relative entropy per particle by $R_N=C_s(1+\log N)^4/N$ and the $L^1$ error of the $j$-particle marginal by $\sqrt{2jR_N}$ for $1\le j\le N$. The alternative leaves existence of such a finite endpoint undecided.

Take any viscosity limit $u$ and $\sigma\ge0$. At radius $r_i=2^{-i}$ define
$$
 p_i(t)=r_i^\gamma\sup_{x\in\mathbb R^3}
     \int_{\overline B(x,r_i)} u_t(v)\,dv,\qquad
 A_n(s,T)=\frac1n\sum_{i=0}^{n-1}\int_s^T p_i(t)\,dt,\quad n\ge1.
$$
The supremum is taken **before** integrating in time. Each $p_i$ is [continuous in time](../FengWangKac/BoltzmannCappedLossObservable.lean) by the $L^1$ estimate. Put
$$
 c_*=\frac{(3+\gamma)\log 2}{2\beta_2\,2^{-\gamma}}>0,
 \qquad \beta_2=\int_{\mathbb S^2}(1-(e\cdot\sigma')^2)b(e\cdot\sigma')\,d\sigma'
$$
for a fixed unit vector $e$, with the angular measure of [Angular.betaTwo](../FengWangKac/BoltzmannAngular.lean).

* For any $T>0$, [CappedLoss.check_at](../FengWangKac/BoltzmannCappedLossEvery.lean) identifies regularity at $T$ with $\liminf_n A_n(s,T)<c_*$ for **some** $0\le s<T$. The [global test](../FengWangKac/BoltzmannCappedLossCriterion.lean) at every positive time is equivalent to classical continuation with the quantitative estimates and implies uniform entropic chaos.
* Let $E$ be the times of failure of local essential boundedness. If $A_n(s,T)\le C$ for infinitely many $n$, then [CappedLoss.finite_singular](../FengWangKac/BoltzmannCappedLossCounting.lean) proves
$$
 \#(E\cap(s,T])<\infty,\qquad c_*\,\#(E\cap(s,T])\le C .
$$
Indeed every singular endpoint costs at least $c_*$ in the limit inferior on any preceding interval. Add the estimates over disjoint half-open intervals ending at the members of an arbitrary finite subset. The theorem makes no assertion that $c_*$ is optimal.
* The [critical Morrey criterion](../FengWangKac/BoltzmannCappedLossMorrey.lean) follows. For each $T>0$ it suffices to have $p_i(t)\le Z(t)$ for all $i$ almost everywhere on some $(s,T]$, with $Z$ integrable there. Shortening the interval makes $\int_s^T Z<c_*$. The scale average also permits different time majorants for different radii.

**What remains to be proved.** It suffices to rule out a first positive $T$ with $\liminf_n A_n(s,T)\ge c_*$ for every $0\le s<T$. A bound exactly at the threshold would still leave this possibility. The available weighted inverse estimates control powers $2+\delta$ for $\delta<\nu$. In the strict supercritical range, $-\gamma=2+\nu+\sigma$ is larger. Estimating $p_i$ directly from a bound of order $2+\delta$ introduces the factor $2^{i(\nu+\sigma-\delta)}$, which grows with $i$.

**Logarithmic cost of growth.** For a fixed density cutoff $M>0$, assume $Z_M\ge0$ is integrable on $(s,T]$ and bounds
$$
 \int |w-x|^\gamma \min\{u_t(w),M\}\,dw
$$
for almost every time and every center. Suppose $\|u_s\|_\infty\le H$ with $H>0$. The [one-cutoff propagation theorem](../FengWangKac/BoltzmannCappedLossPropagation.lean) gives
$$
 2\beta_2\int_s^T Z_M(t)\,dt < \log(M/H)
 \quad\Longrightarrow\quad
 \sup_{s\le t\le T}\|u_t\|_\infty\le M.
$$
The [flux estimate](../FengWangKac/BoltzmannCappedLossEstimate.lean) splits the partner density into its clipped part and its excess at a level $L\le M$. Reverse the pair variables in the excess term and use $L\mathbf 1_{\{u_t>L\}}\le\min(u_t,M)$. The flux on the superlevel set is bounded by $2\beta_2 Z_M(t)(LV_L+E_L)$. The [comparison](../FengWangKac/BoltzmannCappedLossComparison.lean) uses $L(t)=H\exp(2\beta_2\int_s^t Z_M+\varepsilon(t-s))$ with $\varepsilon>0$ small. An [exponential upper support](../FengWangKac/BoltzmannCappedLossSlope.lean) at first contact again handles times outside the almost everywhere bound.

Choose $M=r_n^{-(3+\gamma)}$. The inner ball contributes a constant depending on $\gamma$ because $M r_n^{3+\gamma}=1$. Summing the [dyadic increments](../FengWangKac/BoltzmannCappedLossDyadic.lean) gives a valid majorant
$$
 Z_M(t)=C_\gamma+2^{-\gamma}\sum_{i<n}p_i(t).
$$
At a singular $T$ the preceding strict inequality must fail. Divide by $n$ and pass to the limit inferior to get the threshold $c_*$ whenever the initial slice at $s$ was bounded.

**Arbitrary preceding slices.** At a singular $t$, [CappedLoss.singular_cost](../FengWangKac/BoltzmannCappedLossSlice.lean) gives $n^{-1}\sum_{i<n}p_i(t)\to\infty$. Otherwise along a subsequence the truncated potentials of orders $-\gamma$ and $\kappa=-(\gamma+\nu)$ at $r_n$ are both $O(n)$. This bounds the cap mass by $O(n r_n^{-\gamma})$. Pick $\kappa<a<j<-\gamma$. The cap mass is eventually at most $r_n^j$ along the subsequence, and the [single-scale moment estimate](../FengWangKac/BoltzmannCappedLossSingle.lean) bounds the weighted cap mass by $r_n^a$. The exponential decay of $r_n^{a-\kappa}$ dominates any polynomial in $n$, giving the critical trade condition below. This contradicts singularity.

If the integrated averages stay bounded on a subsequence, [Fatou's lemma applied to truncated averages](../FengWangKac/BoltzmannCappedLossSelection.lean) therefore gives a regular slice in every nonempty subinterval. Start the logarithmic estimate there to obtain the same lower bound on the entire left interval. This proves the test and count without any prior regularity or measure-zero assumption on $E$. A bound below $c_*$ on suitable left intervals for **general** data remains open.

### What the first singular time would look like

Put $\kappa=2+\sigma$ and $\alpha=\nu+\sigma$. Consider the averages
$$
 A_r(t,x)=\int_{\mathbb R^3}e^{-|v-x|/r}f_t(v)\,dv .
$$
For every viscosity limit and $\max(\nu,-2-\gamma)<\delta\le1$, [Backward.compare](../FengWangKac/BoltzmannBackwardMass.lean) gives $A_r(s,x)\le e^{C_\delta} A_r(t,x)$ for $0\le t-s\le r^\delta$ and $s\ge0$, even across exceptional times. The fractional decrease of the test is at most $(|v'-v|/r)^\delta$. The [angular and radial integrals](../FengWangKac/BoltzmannBackwardAngle.lean) are finite by the angular power law and the uniform cubic integral. [Collision reversal and removal of the cutoff](../FengWangKac/BoltzmannBackwardFlux.lean) give the required lower bound on the derivative of $A_r$.

For $0<\sigma<\nu$, [Backward.concentration](../FengWangKac/BoltzmannBackwardTrace.lean) proves that a finite lifespan $T_*$ forces
$$
 \sup_{x,\,r>0}r^{-m}A_r(T_*,x)=+\infty
 \qquad\text{for every }m>\frac{\kappa\alpha}{\nu-\sigma}.
$$
Suppose this supremum is finite. Choose $\alpha<\delta\le1$, $0<p<(\nu-\sigma)/(1-\sigma)$ and $\kappa<j<\min(m,3)$ with $j\delta<(3-j)pm$. The [time integral](../FengWangKac/BoltzmannBackwardWindow.lean) supplies a slice of height at most $M$ within $M^{-p}$ of $T_*$ for every sufficiently large $M$. A subsequent rise to $4M$ gives [a contact](../FengWangKac/BoltzmannBackwardContact.lean) at height between $M$ and $3M$ with arbitrarily large relative growth. Three ranges of radii suffice.

* For $r\le M^{-1/(3-j)}$, the height bounds the ball mass by a constant times $Mr^3\le r^j$.
* Up to $M^{-p/\delta}$, the backward estimate at that larger radius gives a bound of order $M^{-pm/\delta}\le r^j$.
* From $M^{-p/\delta}$ to $1$, apply the backward estimate at $r$.

The [combined estimate](../FengWangKac/BoltzmannBackwardInterpolate.lean) and [polynomial moments](../FengWangKac/BoltzmannBackwardWeight.lean) give the weighted Morrey smallness needed to [bound the relative growth](../FengWangKac/BoltzmannBackwardSlope.lean), a contradiction.

When $(2+\sigma)(\nu+\sigma)<3(\nu-\sigma)$ the first singular slice itself must be essentially unbounded. [Backward.slice_iff](../FengWangKac/BoltzmannBackwardCriterion.lean) shows that an essential upper bound at each positive time suffices for global classical existence and the full chaos estimates. The bound may depend arbitrarily on the time. Excluding such exceptional slices for arbitrary data remains open.

### A criterion on each time slice for the full range

Let $\sigma\ge0$, $\kappa=2+\sigma=-\gamma-\nu$, and let $f_t$ be any viscosity limit for the given data. Thus $2\le\kappa<3$ and $0<\nu<1$. The [three equivalences](../FengWangKac/BoltzmannCapMassCriterion.lean) characterize global classical solvability with the particle conclusions and agreement with this limit at every nonnegative time. Each of the following conditions suffices, and each is necessary.

* For every $t>0$, $f_t$ is essentially bounded.
* For every $t>0$ there are $m_t>\kappa$ and $K_t<\infty$ such that $\int_{\overline B(x,r)} f_t\le K_t r^{m_t}$ for every center and every $0<r\le1$.
* For every $t>0$ and every positive integer $n$, the [critical trace condition](../FengWangKac/BoltzmannHSEcrWindow.lean) holds. There exists $B<\infty$ such that for each $\varepsilon>0$ one can choose **one radius** $0<a\le1$ satisfying both inequalities below simultaneously for all $x$.

$$
\int\frac{f_t(v)}{\max(a,|x-v|)^\kappa}\,dv\le B,\qquad
(1+|x|)^n\int\left(1-\frac{|v-x|^2}{a^2}\right)_+ f_t(v)\,dv
 \le\varepsilon a^\kappa.
$$

The bounds may depend arbitrarily on $t$. The time quantifier includes exceptional times. By the [concentration alternative](../FengWangKac/BoltzmannCapMassAlternative.lean), if the first singular time $T_*$ is finite, then $f_{T_*}$ is essentially unbounded. For every $m>\kappa$, every $K>0$ and every $R>0$, some ball of radius $0<r\le R$ contains mass greater than $Kr^m$ at that very time. These conclusions impose no additional relation between $\sigma$ and $\nu$.

#### Proof of the critical trace criterion

Write $Z_r(t)$ for the maximum over $x$ of the integral against the quadratic cap $(1-|v-x|^2/r^2)_+$. At a maximizing center $x$, [second differences in the three coordinate directions](../FengWangKac/BoltzmannCapMassShell.lean) bound the mass in the shell $\bigl||v-x|-r\bigr|\le s$ by $C(s/r)Z_r(t)$ for $0<s\le r/2$. When both labels and their postcollisional images are inside the ball, conservation of momentum and energy cancels the sum of the two quadratic increments. For small relative speeds the remaining integral is localized to the shell. The [near contribution](../FengWangKac/BoltzmannCapMassNear.lean) is bounded by $C L^6 r^\gamma Z_r(t)^2$ for partners within $Lr$, using $\gamma+3>0$.

The [backward argument](../FengWangKac/BoltzmannHSEcrBackward.lean) propagates the truncated potential estimate on a window of length $\delta a^\nu$ ending at $T_*$. A [localized comparison](../FengWangKac/BoltzmannHSEcrWeight.lean) transfers smallness at radius $a$ to this window. Both the potential bound and $\delta>0$ can be fixed before the small tolerance is chosen.

For $\kappa<j<3$ the [far collision estimate](../FengWangKac/BoltzmannHSEcnEstimate.lean) gives [negative drift](../FengWangKac/BoltzmannCapMassDamping.lean) at a maximum above $a^\kappa\rho^j$ at radius $a\rho$, provided the estimates at larger relative radii are available. The [induction in radius](../FengWangKac/BoltzmannCapMassForward.lean) yields
$$
 Z_{a\rho}(t)\le a^\kappa\rho^j \qquad
 (0<\rho\le1,\quad T_*-\delta a^\nu/2\le t\le T_*).
$$
This gives a [common interval of improved growth](../FengWangKac/BoltzmannCapMassInterval.lean). The [Morrey continuation argument](../FengWangKac/BoltzmannCapMassExclusion.lean) now contradicts maximality. Conversely, a power improvement on a single slice implies the trace condition by [summing the truncated potential and using high moments at distant centers](../FengWangKac/BoltzmannCapMassTrace.lean).

The missing step for arbitrary data is to deduce one of the three conditions from the evolution at every positive time.

### A single weighted inverse moment

The [weighted criterion](../FengWangKac/BoltzmannFocusInverse.lean) uses one integer $p$ chosen from $\kappa$ and $\nu$ alone. For every viscosity limit the following condition is equivalent to global classical solvability, agreement with the limit and the quantitative conclusions.
$$
 \forall t>0,\qquad
 \sup_{x\in\mathbb R^3}\int_{\mathbb R^3}
 \frac{\langle v\rangle^{p} f_t(v)}{|v-x|^\kappa}\,dv <\infty,
 \qquad \langle v\rangle=(1+|v|^2)^{1/2}.
$$
Here $p=n+1$ with any admissible $n$ in the linked theorem. No continuity in $t$, integrability in $t$ or smallness of the displayed supremum is imposed. [Weighted interpolation](../FengWangKac/BoltzmannFocusInterpolation.lean) gives necessity from a power improvement and polynomial moments. For sufficiency the [inverse moment](../FengWangKac/BoltzmannFocusWeight.lean) provides a potential bound and a weighted cap bound, both with possibly large coefficients.

The key estimate holds independently of the weighted assumption. Set
$$
 P_r(t)=\sup_x \int \max(r,|v-x|)^{-\kappa} f_t(v)\,dv.
$$
For every $\tau>0$, finite $X,B\ge0$ and $\varepsilon>0$, [interior_balls](../FengWangKac/BoltzmannFocusBalls.lean) gives $a>0$ such that
$$
 t\ge\tau,\quad 0<r\le a,\quad P_r(t)\le B
 \quad\Longrightarrow\quad
 \sup_{|y|\le X}\int_{\overline B(y,r)}f_t(v)\,dv\le\varepsilon r^\kappa .
$$
Only the potential truncated at the radius being tested enters this implication. The center and time may vary with $r$.

To prove this, localize the quadratic cap around $y$ with the weight $(1+|x-y|^2/(Qr)^2)^{-n}$ on the moving center $x$. The two radii are independent. The [near estimate](../FengWangKac/BoltzmannFocusNear.lean), [exterior damping](../FengWangKac/BoltzmannFocusFar.lean) and [choice of exponents](../FengWangKac/BoltzmannFocusExponents.lean) give a dilation $R>1$ independent of the small radius. Integrating the [derivative of the localized maximum](../FengWangKac/BoltzmannFocusDerivative.lean) gives a [comparison between $r$ and $Rr$](../FengWangKac/BoltzmannFocusDilation.lean) at the same terminal time. A violation at the smaller radius forces a violation at the larger one. Each violation uses a positive amount of the [difference of two smoothed potentials](../FengWangKac/BoltzmannFocusCharge.lean) at the same $y$. The [telescoping sum](../FengWangKac/BoltzmannFocusSum.lean) is bounded by the initial truncated potential. Thus even a finite chain of sufficiently many violations is impossible.

At a finite first singular time $T_*$ the [dichotomy](../FengWangKac/BoltzmannFocusDichotomy.lean) is now explicit. Either $P_r(T_*)\to\infty$ as $r\downarrow0$, or it stays bounded and some $\varepsilon>0$ and integer $n$ satisfy the following property. For every $X$ and all sufficiently small radii there is a center $|x|>X$ with weighted cap mass greater than $\varepsilon r^\kappa$, using weight $(1+|x|)^n$. A bound with one extra power of the weight excludes this second case. The [scale test](../FengWangKac/BoltzmannFocusCriterion.lean) combines these two observations. Deriving the required bounds from the initial data for arbitrary $\sigma>0$ is still open here.

### A quantitative critical trace

[CriticalTrace.criterion](../FengWangKac/BoltzmannCriticalTraceGlobal.lean) allows the truncated inverse moment to diverge. For $2\le\kappa=-\gamma-\nu<3$ there are an integer $n>0$ and $m>0$ depending only on $\kappa,\nu$. On a fixed slice $g=u_t$, put
$$
 B(r)=\max\left\{1,\sup_x\int\frac{g(v)}{\max(r,|v-x|)^\kappa}\,dv\right\},
 \qquad W(r)=r^{-\kappa}\sup_x (1+|x|)^n
 \int(1-|v-x|^2/r^2)_+ g(v)\,dv .
$$
The [test](../FengWangKac/BoltzmannCriticalTraceTrade.lean) is $\inf_{0<r\le1} W(r) B(r)^m=0$ at each positive time. In Lean the two suprema are expressed by uniform upper bounds. At [every singular time](../FengWangKac/BoltzmannSuperlevelSpatial.lean) this product is bounded below by a strictly positive constant at **every radius**. This holds throughout $\sigma\ge0$.

To see the origin of the power, take the exponent $j>\kappa$ of the cap iteration. The [error and waiting time inequalities](../FengWangKac/BoltzmannCriticalTraceThreshold.lean) have a common positive slack $\alpha$. For all sufficiently small $d>0$, pressure up to $d^{-\alpha}$ can be transferred backwards on a [window of length proportional to $d^\alpha r^\nu$](../FengWangKac/BoltzmannCriticalTraceFamily.lean). The cap iteration then applies if $W(r)\le d^j/2^{n+1}$. Taking $d$ proportional to $B(r)^{-1/\alpha}$ gives [the power $m=j/\alpha$](../FengWangKac/BoltzmannCriticalTraceProduct.lean).

#### Summability above exponent one

Let $r_i=2^{-i}$, let $W_i\ge W(r_i)$, and set $q=1+1/m>1$. Both of the following are [equivalent criteria](../FengWangKac/BoltzmannCriticalTraceEquivalence.lean) when imposed at every positive time, with a separate sequence of bounds on each slice.
* $\sum_i W_i^q<\infty$.
* $\liminf_{N\to\infty}(\log N)^{-1}\sum_{i<N} W_i^q=0$.

Indeed $B(r_i)$ is [bounded by](../FengWangKac/BoltzmannCriticalTraceSum.lean) $B_i=1+128\cdot2^\kappa\sum_{k<i}W_k$. Failure of the test forces $W_i B_i^m\ge\varepsilon$ for every $i$. Summing this gives [polynomial growth](../FengWangKac/BoltzmannCriticalTraceNecessary.lean) $B_N\ge(\varepsilon N)^{1/(1+m)}$. Also $W_i/B_i\le\varepsilon^{-1/m}W_i^q$, so the product of the ratios $B_{i+1}/B_i$ is bounded by $\exp(C\sum_{i<N} W_i^q)$. Together these imply [logarithmic divergence](../FengWangKac/BoltzmannCriticalTraceLogarithm.lean) at exponent $q$. Conversely every bounded slice admits [geometrically decaying bounds](../FengWangKac/BoltzmannCriticalTraceReverse.lean) by the moment estimates.

#### A critical Lorentz test

Set $p_c=3/(3-\kappa)$ and take the same $n>0$ and $q>1$ as above. [LorentzTrace.lorentz_iff](../FengWangKac/BoltzmannLorentzTraceGlobal.lean) uses the large-value part of the weighted Lorentz condition $F(v)=\langle v\rangle^n u_t(v)\in L^{p_c,q}$. It is imposed separately at each $t>0$, without time uniformity. The [exact dyadic formulation](../FengWangKac/BoltzmannLorentzTraceQuantiles.lean) requires levels $L_i\ge0$ with
$$
 |\{F>L_i\}|\le r_i^3,\qquad
 z_i=L_i r_i^{3-\kappa},\qquad \sum_{i\ge0} z_i^q<\infty .
$$
Here $r_i=2^{-i}$. The low-value part is controlled by the velocity moments. The code uses these distribution inequalities directly. This condition is equivalent to the global conclusion when tested at every positive time, and to [regularity at the tested time](../FengWangKac/BoltzmannSuperlevelSpatial.lean) for every $\sigma\ge0$.

Write $Y_i=r_i^{-\kappa}\int_{\{F>L_i\}}F$. [Splitting at level $L_{i+1}$](../FengWangKac/BoltzmannLorentzTraceLayer.lean) gives $Y_i\le 2^{3-\kappa}z_{i+1}+2^{-\kappa}Y_{i+1}$. Absolute continuity gives $r_i^\kappa Y_i\to0$. Since $z$ is bounded, [backward iteration](../FengWangKac/BoltzmannLorentzTraceRemainder.lean) first bounds $Y$ uniformly. Raising the inequality to power $q$ gives a coefficient at most $1/2$ on $Y_{i+1}^q$ because $\kappa\ge2$. Thus [the normalized tails are summable to power $q$](../FengWangKac/BoltzmannLorentzTraceTail.lean). The [localized cap estimate](../FengWangKac/BoltzmannLorentzTraceBall.lean) allows $W_i=3^n((4\pi/3)z_i+Y_i)$. Conversely a bounded slice satisfies the [quantile test by Chebyshev's inequality and high moments](../FengWangKac/BoltzmannLorentzTraceBounded.lean). A proof of the quantile test from general initial data remains open.

### Unweighted criteria on a single time slice

Throughout $2\le\kappa=-(\gamma+\nu)<3$, fix $T>0$ and write $g=u_T$. All five tests below concern $g$ alone. The [choice of exponents](../FengWangKac/BoltzmannTraceLocalPlan.lean) depends only on $\kappa,\nu$. Write $m>0$ for the new trade exponent, $q=1+1/m$, $p_c=3/(3-\kappa)$ and

$$
 B(r)=\max\left\{1,\sup_x\int\frac{g(v)}{\max(r,|v-x|)^\kappa}\,dv\right\},\qquad
 W(r)=r^{-\kappa}\sup_x\int (1-|v-x|^2/r^2)_+ g(v)\,dv .
$$

[Single.trade_at, thin_at, summed_at and lorentz_at](../FengWangKac/BoltzmannTraceLocalEquivalence.lean) show that each of the following is equivalent to regularity at $T$.

1. $\inf_{0<r\le1}W(r)B(r)^m=0$.
2. $\liminf_{N\to\infty}(\log N)^{-1}\sum_{i<N}W(2^{-i})^q=0$.
3. $\sum_{i\ge0}W(2^{-i})^q<\infty$.
4. The high-value part of $g$ belongs to $L^{p_c,q}$. The [dyadic quantile formulation](../FengWangKac/BoltzmannLorentzTraceQuantiles.lean) uses the weight exponent zero.

The [fifth test](../FengWangKac/BoltzmannTraceLocalLogCriterion.lean) uses the pressure alone. For a fixed $\alpha>0$ from the proof, it suffices that

$$
 B(r)\le (\log(1/r))^\alpha
 \quad\text{along some sequence }r\downarrow0 .
$$

In particular, boundedness of the unweighted inverse moment uniformly in the center suffices. The [obstruction theorem](../FengWangKac/BoltzmannTraceLocalLogGlobal.lean) gives the strict reverse inequality at every sufficiently small radius at a singular time. The centers witnessing failure may vary with the radius.

**Proof of the removal of the weight.** Suppose $B(r)\le\rho^{-\mu}$ with $\rho$ small. A [single-time radius step](../FengWangKac/BoltzmannTraceLocalRegion.lean) applies in the expanding region $\langle y\rangle\le\rho^{-\mu}$. On its boundary, a high moment starts the downward iteration at a radius polynomial in $\rho$. For any more distant center, replace $\rho$ by the smaller parameter determined by $\langle y\rangle=\rho^{-\mu}$, which only relaxes the pressure budget. This gives the [weighted estimate outside the region](../FengWangKac/BoltzmannTraceLocalLift.lean). Inside, a power of the budget controls the missing weight. The resulting [upgrade](../FengWangKac/BoltzmannTraceLocalTrade.lean) yields the weighted trace test. For the fifth test, inside the same region the number of steps paid for by the pressure is bounded by a power of $1/\rho$. The [logarithmic radius estimate](../FengWangKac/BoltzmannTraceLocalLogLevel.lean) ensures room for more steps by choosing $\rho$ to be a sufficiently small negative power of $\log(1/r)$. This forces the small cap estimate.

The [global Lorentz theorem](../FengWangKac/BoltzmannTraceLocalGlobal.lean) and [global logarithmic theorem](../FengWangKac/BoltzmannTraceLocalLogGlobal.lean) allow arbitrary time dependence of the slice bounds. Their uniform-chaos implications require the corresponding condition only at the terminal times of intervals of pointwise chaos. Verifying any of these conditions for every admissible datum is still required for the general strictly supercritical assertion.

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


## The two-particle criterion for all times

Fix any viscosity limit $f$ from the scheme and the canonical exchangeable particle solutions $F_N$ starting from $f_0^{\otimes N}$. The theorem [PairLimit.iff_weak_pair](../FengWangKac/BoltzmannPairLimitReverse.lean) proves the equivalence of the following assertions.

1. For Lebesgue-almost every $t>0$, the two-particle marginal converges narrowly to $f_t\otimes f_t$. The [Lean definition](../FengWangKac/BoltzmannHSLtWeak.lean) tests the average over unordered pairs against every bounded continuous function of two velocities. By exchangeability the [expectation](../FengWangKac/BoltzmannHSLtRead.lean) is half the ordinary two-particle expectation.
2. The normalized relative entropy tends to zero uniformly over $t\ge0$, and for each fixed $k\ge1$ the first $k$ marginals converge in $L^1$ uniformly on the same half-line. The [conclusions](../FengWangKac/BoltzmannPairLimitTransfer.lean) include finiteness of the entropy for every $N\ge2$ and $t\ge0$.

The implication from the first assertion uses the particle dynamics. The [pair entropy bound](../FengWangKac/BoltzmannHSLtDual.lean) extends the convergence to every bounded measurable pair test. For a bounded measurable collision test $h$ let $h'$ denote its value under collision reversal. For $W_0$ obtained by cutting off small deflections, small relative speeds and large pair energies, set

$$
 J_h(v,w)=\int W_0(v,w,\sigma)(h-e^{h'}+1)\,d\sigma .
$$

For a Maxwellian $G$, write $E_N(t)=N^{-1}D(F_N(t)\mid G^{\otimes N})$. The [particle inequality](../FengWangKac/BoltzmannPairLimitFull.lean) is

$$
 E_N(s)-E_N(t)\ \ge\
 \frac{1}{N(N-1)}\int_s^t\sum_{i<j}\mathbb E_{F_N(r)}J_h(V_i,V_j)\,dr.
$$

[Passing to the limit](../FengWangKac/BoltzmannPairLimitLaw.lean) gives a lower bound on the limiting drop for each fixed test. The [bounded logarithmic tests](../FengWangKac/BoltzmannHSUvWindow.lean) recover $\mathcal D(f_r)$ at any fixed $r$. A [finite partition of time](../FengWangKac/BoltzmannHSUvGluing.lean) and the exact entropy balance then give $\liminf_N(E_N(s)-E_N(t))\ge\mathcal H(f_s)-\mathcal H(f_t)$.

At $s=0$ the initial law is a product. Conservation of energy converts the last inequality into $\limsup_N E_N(t)\le D(f_t\mid G)$. Choose a centered Maxwellian decaying at least as fast as the common Gaussian lower bound. The [one-sided truncation](../FengWangKac/BoltzmannPairLimitMarginal.lean) of $\log(f_t/G)$ now gives [entropic convergence](../FengWangKac/BoltzmannPairLimitUpper.lean) at each time where pair convergence holds.

Finally, [joint convergence](../FengWangKac/BoltzmannCompactChaosZero.lean) along every sequence $N_j\to\infty$, $t_j\to t\ge0$ follows from convergence on any dense set of times. Relaxation, the time-independent Gaussian lower bound and contraction relative to equilibrium give the [uniform estimate on the half-line](../FengWangKac/BoltzmannCompactChaosTransfer.lean). The converse follows from the two-label Pinsker estimate.

For general data beyond the known global classical range, the first assertion remains to be proved. The equivalence supplies a separate route to qualitative chaos that requires no rate of two-particle convergence.

### A single time and entropy after that time

Suppose $\nu<1$ and retain the initial data and spherical gap assumptions. Write $H_N(t)=N^{-1}D(F_N(t)\mid f_t^{\otimes N})$, and let $\mathcal C$ be the set of all $s\ge0$ at which the two-particle marginal converges narrowly to $f_s^{\otimes 2}$. For every individual $s\ge0$,
$$
 s\in\mathcal C \quad\Longleftrightarrow\quad H_N(s)\longrightarrow 0 .
$$
[The single-time theorem](../FengWangKac/BoltzmannStaticPoint.lean) imposes no hypothesis on convergence at other times. On $\mathcal C\cap[0,T]$ the entropy convergence is uniform for every $T<\infty$. When $\gamma+\nu\le-2$, the [joint large-time limit](../FengWangKac/BoltzmannLargeTimeResult.lean) makes it uniform on all of $\mathcal C$.

Here is the static argument for the forward implication. For an exchangeable density $F_N$ and a positive reference $g$, assume a uniform per-label Fisher bound, the same kinetic energy per label as $g$, a bound $-\log g(v)\le C\langle v\rangle^2$ and a bound on the moment of order $2(m+1)$ of $g$. Let $Y_k=\int q^{\otimes k}\,d\lambda(q)$ be a consistent mixture, and put
$$
 D_\lambda(g)=\frac12\int\|q-g\|_1\,d\lambda(q).
$$
For fixed $m\ge1$, $R\ge1$ and $\varepsilon>0$, [one finite marginal order](../FengWangKac/BoltzmannStaticEstimate.lean) $k$, a tolerance $\delta>0$ and a threshold $N_0$ suffice. Whenever $N\ge\max(N_0,k)$ and $\|F_N^{(k)}-Y_k\|_1\le\delta$,
$$
 N^{-1}D(F_N\mid g^{\otimes N})
 \le K_m\big(R^{-m}+R D_\lambda(g)\big)+\varepsilon .
$$
The constants in the [kinetic application](../FengWangKac/BoltzmannStaticEvolution.lean) are uniform in time. The underlying one-site estimate for a conditional density $p$ retains the signed term
$$
 C\int \langle v\rangle^2(p-g)(v)\,dv
$$
and bounds the remaining terms by $(2+C)R\|p-g\|_1$ and $O(R^{-m})$ times one plus the Fisher information and the energy of $p$. Indeed, [the scalar comparison](../FengWangKac/BoltzmannStaticScalar.lean) charges the large-velocity tail to $g$ and the high-density tail to $p^{3/2}$. The energy term [cancels after conditioning](../FengWangKac/BoltzmannStaticEnergy.lean).

By [compactness in $L^1$](../FengWangKac/BoltzmannStaticCompact.lean), a [finite family of tests](../FengWangKac/BoltzmannStaticNet.lean) with values in $[0,1]$ detects the variation up to an arbitrarily small multiple of the one-site cost. The size of the family is bounded independently of $g$. For each test its conditional mean is the [expected empirical mean](../FengWangKac/BoltzmannStaticProjected.lean) over any $k$ unrevealed labels. Taking the largest discrepancy inside this expectation and then [averaging over the revealed labels](../FengWangKac/BoltzmannStaticPayment.lean) reduces the estimate to the $k$-particle law. Under a product law the empirical error is uniformly small for large $k$ by [the variance bound](../FengWangKac/BoltzmannStaticVariance.lean), including for densities with vacuum. [Integrating over the mixture](../FengWangKac/BoltzmannStaticMixture.lean) therefore costs at most $D_\lambda(g)$ plus an arbitrarily small error. In the [sum of the entropy increments](../FengWangKac/BoltzmannStaticChain.lean), the last $k+2$ terms contribute $O((k+2)/N)$ to the normalized entropy with the other parameters fixed.

For the evolving laws, [compactness of all marginal paths](../FengWangKac/BoltzmannStaticEnvelope.lean) allows one hierarchy to be used throughout each compact time interval for each sufficiently large $N$. At a time in $\mathcal C$ the one- and two-particle laws of any such hierarchy [force its mixing law to be a point mass](../FengWangKac/BoltzmannHSUbcRigid.lean). Taking $R$ large and then $N$ large proves the assertion.

#### Quantitative departure from a factorized time

Let $\gamma+\nu\le-2$ and $A=-2-\gamma\in(0,1)$. For every fixed $k\ge1$, $0<p<2/A$ and $\varepsilon>0$, all sufficiently large $N$ satisfy
$$
 \begin{aligned}
 \|F_N^{(k)}(t)-f_t^{\otimes k}\|_1 &\le C k(t-s)^{2/A}+\varepsilon,\\
 H_N(t)&\le C_p(t-s)^p+\varepsilon
 \end{aligned}
 \qquad(s\in\mathcal C,\ t\ge s).
$$
The thresholds in the [marginal](../FengWangKac/BoltzmannSharpTransferGlobal.lean) and [entropy](../FengWangKac/BoltzmannStaticDeparture.lean) estimates are independent of both times. These are bounds on departure in elapsed time. They give no quantitative rate in $N$ for the tolerance.

For the proof, keep the low-speed cutoff $\rho$ in the integral of $|z|^{-2}$. The Fisher and cubic bounds control the average of a translated absolute gradient against a second density. [Integrating in $z$](../FengWangKac/BoltzmannSharpTransferAverage.lean) gains a factor of $\rho$. In the [hierarchy comparison](../FengWangKac/BoltzmannSharpTransferUniform.lean) the coefficient of the variation gap is $O(\rho^{-A})$ and the additive error is $O(\rho^{2-A})$. With $\rho=(t-s)^{1/A}$ the [integrated inequality](../FengWangKac/BoltzmannSharpTransferTime.lean) gives $D_{\lambda_t}(f_t)\le C(t-s)^{2/A}$ if the gap was zero at $s$. The [overlap of product densities](../FengWangKac/BoltzmannSharpTransferMarginal.lean) gives the factor $2k$ multiplying this gap. For the entropy, optimize $R^{-m}+R\min(1,(t-s)^{2/A})$ by a [finite choice of scales at each tolerance](../FengWangKac/BoltzmannStaticYoung.lean). This gives the exponent $(2/A)m/(m+1)$ for every $m\ge1$. The estimates allow nonzero departure immediately after a singular time. Whether $\mathcal C=[0,\infty)$ remains open for general strictly supercritical data.

#### A bound using the physical weak gradient

Let $\sigma=-2-\gamma-\nu>0$, $A=-2-\gamma$, $c_b=8\int \theta\,d\beta(\theta)$, with the folded angular measure. Write $g_t=|\nabla f_t|=\sqrt{f_t}\,|2\nabla\sqrt{f_t}|$, with both derivatives in the distributional sense. Put
$$
 P_r(t)=\sup_w\int\max(r,|v-w|)^{\gamma+1}g_t(v)\,dv,\qquad
 J(t)=\sup_{w\in D}\int |v-w|^{-1-\nu}g_t(v)\,dv ,
$$
where $D$ is a fixed countable dense set of centers. The second formula is used almost everywhere. For $r>0$ the first integral is [continuous in the center](../FengWangKac/BoltzmannGradientChaosCharge.lean), so the same countable set suffices and [the supremum is measurable](../FengWangKac/BoltzmannGradientChaosPrice.lean). For almost every $t$, $P_r(t)\le r^{-\sigma}J(t)$ for all $r>0$, and [the integral of $J$ on every unit interval is uniformly bounded](../FengWangKac/BoltzmannGradientChaosBudget.lean). Indeed, the [pointwise inequality](../FengWangKac/BoltzmannGradientChaosKernel.lean) for the second integrand uses the sum of the two endpoint potentials of orders $\nu$ and $2+\nu$. Neither definition uses the approximating sequence.

For $s\in\mathcal C$ and $t\ge s$ set
$$
 d(s,t)=t-s+\int_s^t J(a)\,da,\qquad
 X(s,t)=\min\{1,(t-s)^{2/A},(t-s)d(s,t)^{(\gamma+4)/\sigma}\}.
$$
For every $k,m\ge1$ and $\varepsilon>0$, all sufficiently large $N$ satisfy, simultaneously for all such $s,t$,
$$
 \|F_N^{(k)}(t)-f_t^{\otimes k}\|_1\le C k X(s,t)+\varepsilon,\qquad
 H_N(t)\le C_m X(s,t)^{m/(m+1)}+\varepsilon.
$$
See [GradientChaos.marginals](../FengWangKac/BoltzmannGradientChaosMarginal.lean) and [GradientChaos.entropy](../FengWangKac/BoltzmannGradientChaosEntropy.lean). In particular, where $d(s,s+h)=O(h)$, the additional term has exponent $(2-\nu)/\sigma>2/A$. The unit interval estimate alone does not imply this linear bound at a possible first loss.

To prove the estimates, [smooth in velocity](../FengWangKac/BoltzmannGradientChaosMollify.lean) and move the derivative onto the density by its [weak derivative identity](../FengWangKac/BoltzmannGradientChaosDerivative.lean). [Averaging over translated centers](../FengWangKac/BoltzmannGradientChaosAverage.lean) preserves the bound $P_r$. Integrating along the scattering arc for speeds at least $2r$ and passing to the limit in $L^1$ gives [the comparison coefficient $c_bP_r$](../FengWangKac/BoltzmannGradientChaosTransfer.lean). The error stays bounded by $C(2r)^{\gamma+4}$. Choose $r=d(s,t)^{1/\sigma}$ for $t>s$ so that [the integrated coefficient is at most $c_b$](../FengWangKac/BoltzmannGradientChaosStability.lean). Combine with the elapsed-time estimate before passing to the particles.

The same comparison yields a [necessary condition for failure of uniform entropic chaos](../FengWangKac/BoltzmannGradientChaosObstruction.lean). There would be a singular $s>0$ with $[0,s]\subset\mathcal C$ such that for **every** $t>s$,
$$
 c_b\int_s^t P_{4^{-n}}(a)\,da> n/2
 \qquad\text{for all sufficiently large }n.
$$
Otherwise [on an unbounded sequence of scales](../FengWangKac/BoltzmannGradientChaosTest.lean) amplification by $2^n$ would be overcome by the $O(4^{-n})$ integrated remainder. The endpoint bound allows $O(4^{n\sigma})$ growth on a fixed interval, leaving a gap for general data.

#### Improvement at a fixed starting time

For a fixed $s\in\mathcal C$ the [full sequence](../FengWangKac/BoltzmannArrivalMarginal.lean) satisfies a stronger bound. For each $k\ge1$ and $\eta>0$ there exists $\delta>0$ such that for every $\varepsilon>0$ and all sufficiently large $N$,
$$
 \|F_N^{(k)}(t)-f_t^{\otimes k}\|_1 \le \eta(t-s)^{2/A}+\varepsilon
 \qquad(s\le t\le s+\delta).
$$
In particular the upper limit as $N\to\infty$ is $o((t-s)^{2/A})$ from the right. The choice of $\delta$ may depend on $s$.

At any fixed $s\ge0$, including possible singular times, [the excess above $c/r$](../FengWangKac/BoltzmannArrivalCone.lean) is $o(r^2)$ uniformly on $[s,s+Hr^A]$ for each fixed $c,H>0$. Indeed, choose $z>0$ small enough that $2z\le c$ and the superlevel estimate propagates the excess at level $z/r$ through this interval. The initial excess is bounded by $(r/z)^2\int_{\{f_s>z/r\}}f_s^3$. Letting $c$ decrease gives
$$
 \sup_{\substack{t\ge0,\ |t-s|\le Hr^A\\x\in\mathbb R^3}}
 r^{-2}\int_{B_r(x)} f_t(v)\,dv \longrightarrow 0 .
$$
The [two-sided statement](../FengWangKac/BoltzmannArrivalMass.lean) uses the earlier backward estimate for $t<s$. On the forward interval, split the integral of $|v-x|^{-2-2A}f_t(v)$ over $|v-x|\ge r$ at $Lr$. For fixed $L>1$ the near part is $o(r^{-2A})$. The Hardy bound controls the outer part by $C(Lr)^{-2A}$. Thus the [growth coefficient](../FengWangKac/BoltzmannArrivalSmall.lean) at cutoff $2r$ is $o(r^{-A})$. The [amplification factor](../FengWangKac/BoltzmannArrivalBound.lean) can be taken equal to four for every fixed $H$ once $r$ is sufficiently small. Choosing $r=c(t-s)^{1/A}$ and then letting $c$ decrease proves [little-o contact of the mixture gap](../FengWangKac/BoltzmannArrivalContact.lean) whenever it vanishes at $s$.

#### Comparison after a positive delay

Write $p=2/A$, $q=\gamma+4=2-A$ and $\mathcal J_\rho(s,t)=c_b\int_s^t P_\rho(a)\,da$. For the total variation gap $D$ of a limiting mixture, [Delayed.stability](../FengWangKac/BoltzmannDelayedGradient.lean) gives
$$
 D(t)\le e^{\mathcal J_\rho(s,t)}(D(s)+C(t-s)\rho^q).
$$
Here $C$ is independent of $s,t,\rho$ for this mixture. The [exponential estimate](../FengWangKac/BoltzmannDelayedGrowth.lean) keeps the coefficient in the exponent. To see the significance of the delay, suppose that uniform entropic chaos fails. [There is a singular time](../FengWangKac/BoltzmannDelayedWitness.lean) $s$ with $[0,s]\subset\mathcal C$ such that for every $H>0$ there are $s<T<s+H$ and a mixture with $D(s)=0<D(T)$. Thus $D(s+\tau)=o(\tau^p)$. By [Delayed.failure](../FengWangKac/BoltzmannDelayedObstruction.lean) there is $\eta>0$ depending on $s,H$ such that for every $K>0$, for all sufficiently small $\tau>0$ and **all** $\rho>0$,
$$
 e^{\mathcal J_\rho(s+\tau,s+H)}\tau^p>K\quad\text{or}\quad
 e^{\mathcal J_\rho(s+\tau,s+H)}\rho^q>\eta.
$$
The interval immediately to the right of $s$ is omitted.

More generally take $H=y_0\ge y_1\ge\cdots>0$ and arbitrary $\rho_i>0$. Set
$$
 B_i=\mathcal J_{\rho_i}(s+y_{i+1},s+y_i),\qquad
 G_n=\exp\left(\sum_{i<n}B_i\right),\qquad
 R_n=\sum_{i<n}G_{i+1}(y_i-y_{i+1})\rho_i^q .
$$
[Iteration stopped at $T$](../FengWangKac/BoltzmannDelayedIteration.lean) gives $D(T)\le G_nD(\min(T,s+y_n))+C R_n$. Thus for some $\eta>0$ and each fixed $K>0$, all choices with sufficiently small $y_n$ satisfy $G_n y_n^p>K$ or $R_n>\eta$. Conversely [Delayed.chaos](../FengWangKac/BoltzmannDelayedCriterion.lean) proves uniform entropic chaos if at every such $s$ one can fix $H,K>0$ and make both $y_n$ and $R_n$ arbitrarily small with $G_n y_n^p\le K$.

For $y_i=H2^{-i}$ and a single cutoff $\rho$, the bound $G_i y_i^p\le K$ for $i\le n$ gives [the estimate](../FengWangKac/BoltzmannDelayedRemainder.lean) $R_n\le 2K\rho^q y_n^{1-p}$. Since $q/A=p-1$, [failure forces the following logarithmic growth](../FengWangKac/BoltzmannDelayedLogarithmic.lean) at the same $s$. For every $H>0$ and $M\in\mathbb R$, some $c>0$ works for all sufficiently large $n$ and all $0<\rho\le c y_n^{1/A}$. At least one $i\le n$ then satisfies
$$
 \mathcal J_\rho(s+y_i,s+H)>M+p\,i\log 2.
$$

#### Summing the truncated gradient potentials

For every viscosity limit in the strictly supercritical range, with $r_j=2^{-j}$, [GradientSum.bound and GradientSum.summable](../FengWangKac/BoltzmannGradientSumAction.lean) give
$$
 \sum_{j\ge0} r_j^\sigma \mathcal J_{r_j}(s,t)\le C(1+t-s)
 \qquad(0\le s\le t).
$$
This holds even across singular times. First [sum the truncated potentials](../FengWangKac/BoltzmannGradientSumPotential.lean) of the density at order $-\gamma$, with independently selected centers and the weights $r_j^\sigma$, and [pass to the limit](../FengWangKac/BoltzmannGradientSumLimit.lean). For the [gradient estimate](../FengWangKac/BoltzmannGradientSumKernel.lean) put $z=|\nabla\log f|$ on the positive set and $R=\max(r_j,|v-w|)$. Use $R^{\gamma+1}z\le R^\gamma$ for $zR\le1$. Otherwise bound $R^{\gamma+1}$ by the minimum of $r_j^{\gamma+1}$ and $(z/a)^{-1-\gamma}$ with $a=(3+\gamma)/6$. Summing the resulting two geometric ranges costs at most $Cz^{2+\nu}$ after multiplication by $z$. The weak gradient identity also covers the zero set. [Taking the suprema and integrating in time](../FengWangKac/BoltzmannGradientSumIntegrated.lean) uses the previously proved logarithmic gradient moment. This summability alone still permits faster than logarithmic growth of the individual unweighted integrals.

#### A cutoff that varies with elapsed time

Keep $y_i=H2^{-i}$ and take $\rho_i=c\,y_{i+1}^{1/A}$. All statements of convergence in this paragraph are for fixed $c,H>0$ and fixed $s\ge0$, including a possible singular $s$. In this notation [the integral $B_i$ tends to zero](../FengWangKac/BoltzmannDelayedVanishing.lean). Indeed, the small ball mass and the exterior potential bound on each fixed forward cone imply
$$
 \sup_{\substack{s\le t\le s+Lr^A\\w\in\mathbb R^3}}
 \int \max(r,|v-w|)^{2\gamma+2} f_t(v)\,dv=o(r^{-2A})
 \qquad (r\downarrow0)
$$
for every $L>0$. Combine [the square potential](../FengWangKac/BoltzmannDelayedSquare.lean) with Fisher information to obtain [$P_r(t)=o(r^{-A})$ uniformly on the cone](../FengWangKac/BoltzmannDelayedPrice.lean). The interval for $B_i$ lies in this cone for $r=\rho_i$ and $L=2/c^A$.

Put $V_n=G_n y_n^p$. Then $V_{n+1}/V_n=2^{-p}e^{B_n}\to2^{-p}<1$. Hence [the series converges](../FengWangKac/BoltzmannDelayedSeries.lean), and the [exact remainder identity](../FengWangKac/BoltzmannDelayedExact.lean) is
$$
 R_n=c^q\sum_{j=1}^n V_j,\qquad R_\infty(c)=c^q\sum_{j\ge1}V_j.
$$
When $D(s)=0$, [Delayed.gap_series](../FengWangKac/BoltzmannDelayedGap.lean) gives $D(T)\le C R_\infty(c)$ **simultaneously for all** $s\le T\le s+H$. The initial term vanishes by the contact estimate and $V_n\to0$. By [Delayed.total_chaos](../FengWangKac/BoltzmannDelayedTotal.lean), it suffices at each singular $s$ with $[0,s]\subset\mathcal C$ to have some $H>0$ with $\inf_{c>0}R_\infty(c)=0$. This infimum is still uncontrolled for general data. Convergence for each individual $c$ gives no uniform bound as $c$ decreases.

For a more explicit test let $0<\alpha<p$. The [maximum](../FengWangKac/BoltzmannDelayedMaximum.lean)
$$
 M_\alpha(c)=\max_{n\ge0}\left(\sum_{i<n} B_i-\alpha n\log 2\right)
$$
is attained at a finite index since the increments eventually become negative. The [geometric estimate](../FengWangKac/BoltzmannDelayedScaling.lean) gives the factor $(2^{p-\alpha}-1)^{-1}$ when the growth is bounded by $e^M2^{\alpha n}$. At a possible first loss, [Delayed.log_loss](../FengWangKac/BoltzmannDelayedLogLoss.lean) gives for every $H>0$ some $\eta>0$ independent of $\alpha,c$ such that
$$
 M_\alpha(c)>q\log(1/c)+\log\big(\eta(2^{p-\alpha}-1)\big)
 \qquad (0<\alpha<p,\ c>0).
$$
The [corresponding sufficient test](../FengWangKac/BoltzmannDelayedVariable.lean) allows the intercept to grow and the slope to vary with $c$. One can also use only the [finitely many intervals](../FengWangKac/BoltzmannDelayedExcess.lean) with $B_i>\alpha\log 2$. By [Delayed.threshold_chaos](../FengWangKac/BoltzmannDelayedThreshold.lean) it suffices at each such $s$ to find $H>0$ and $0<\alpha<p$ for which
$$
 q\log(1/c)-\sum_{i\ge0} (B_i-\alpha\log 2)_+
$$
is unbounded above as $c$ ranges over positive numbers. The number of contributing intervals can depend on $c$.

### A scalar test for the remaining convergence

[PairLimit.Action.iff_aggregate](../FengWangKac/BoltzmannHSLuAggregate.lean) gives another equivalent condition. Enumerate the [fixed compactly supported $C^2$ tests](../FengWangKac/BoltzmannHSLuDense.lean) paired with all nonnegative integer horizons as $(\psi_j,T_j)_{j\ge0}$. With $\mu_N$ the empirical velocity measure, set
$$
 a_N=\sum_{j\ge0}\frac{2^{-j}}{8(T_j+1)}
   \int_0^{T_j}\mathbb E_{F_N(t)}
   \left[\left(\int\psi_j\,d\mu_N-\int\psi_j f_t\right)^2\right]dt .
$$
Then $0\le a_N\le1$ for $N\ge2$, and uniform entropic chaos is equivalent to $a_N\to0$. The proof uses an [entropy-based time modulus](../FengWangKac/BoltzmannHSLuModulus.lean) independent of $N$. No rate in $N$ enters this criterion.

### Particle hierarchies and conditional laws

For $\nu<1$, [Fisher control of the physical particle laws](../FengWangKac/BoltzmannHSLwkParticles.lean) gives a [compactness theorem for the marginals](../FengWangKac/BoltzmannHSLwqHierarchy.lean). Along a common subsequence every fixed marginal converges on compact time intervals in [weighted $L^1$](../FengWangKac/BoltzmannHSLwrUniform.lean) with weight $1+\sum_i |v_i|^2$. Its limit solves the infinite hierarchy. At each fixed time the [de Finetti representation](../FengWangKac/BoltzmannHSLwzDeFinetti.lean) gives a mixture of product densities and preserves the initial Fisher bound in expectation. It does not imply that the mixture is concentrated on a single density. [Factorization of all pair limits](../FengWangKac/BoltzmannHSLwsFactor.lean) is equivalent to uniform entropic chaos in the setting of the two-particle criterion. [Pair uniqueness in the hierarchy](../FengWangKac/BoltzmannHSLwtHierarchy.lean) is a sufficient condition.

### A sufficient uniqueness theorem for the one-particle equation

Fix a viscosity limit $u$ and $0<\nu<1$. For each $T>0$, consider a jointly measurable family $g$ of probability densities defined almost everywhere on $(0,T)$ with
$$
 \int_0^T \left(I(g_s)+\int \langle v\rangle^4 g_s(v)\,dv\right)\,ds<\infty .
$$
Here the [Fisher bound](../FengWangKac/BoltzmannHSLxxSlice.lean) is the variational one, with a measurable integrable majorant for both terms. The [weak equation](../FengWangKac/BoltzmannTransportEquation.lean) holds for every nonnegative bounded Lipschitz $C^2$ test $\psi$ on a common full-measure set of times,
$$
 \int \psi\,g_t=\int\psi\,f_0+
 \int_0^t\iiint(\psi(v')-\psi(v))\,|v-w|^\gamma b\,g_s(v)g_s(w)\,d\sigma\,dw\,dv\,ds .
$$
It also holds for signed compactly supported $C^2$ tests.

If some subsequential marginal at a positive time differs from the corresponding tensor of $u$, [Transport.from_limit](../FengWangKac/BoltzmannTransportChaos.lean) constructs such a $g$ differing from $u$ on a set of times of positive measure. The proof uses the hierarchy to select [approximate trajectories](../FengWangKac/BoltzmannHSLxxFatou.lean) on a countable family of tests, passes to the limit in the [collision drift](../FengWangKac/BoltzmannTransportDrift.lean), and [retains a terminal discrepancy](../FengWangKac/BoltzmannTransportGap.lean).

[Equation.conserves](../FengWangKac/BoltzmannTransportConservation.lean) gives the initial mass, momentum and kinetic energy almost everywhere in time. For $a=|v-x|^2$, use $\psi_\delta(v)=a/(1+\delta a)$. The [sum of both increments](../FengWangKac/BoltzmannTransportCancellation.lean) is bounded in absolute value by $16 |v-w|\,|v'-v|$, independently of $\delta$ and $x$. [Exchange symmetry and the Fisher bound](../FengWangKac/BoltzmannTransportPairDrift.lean) permit dominated convergence first in the collision variables and then in time. Varying $x$ recovers all momentum components.

Consequently [ConservativeUniqueness.chaos](../FengWangKac/BoltzmannTransportConservative.lean) gives uniform entropic chaos if every such conservative solution equals $u$ almost everywhere in time and velocity. This uniqueness statement remains open in the general supercritical case.

For data in the manuscript, one can further restrict uniqueness to solutions with **all polynomial moments locally bounded in time**. [Equation.moments](../FengWangKac/BoltzmannTransportMoments.lean) obtains these bounds on one full-measure set of times. For $n\ge0$, test with $(|v|^2/(1+\delta |v|^2))^{n+1}$. The absolute value of the [combined increment](../FengWangKac/BoltzmannTransportPowerCost.lean) is at most
$$
 C_n (|v|^2+|w|^2)^n |v-w|\,|v'-v|.
$$
The [collision integral](../FengWangKac/BoltzmannTransportMomentFlow.lean) is bounded by a constant times $(1+J(t))\int |v|^{2n}g_t(v)\,dv$, with $J$ the integrable Fisher majorant. [Induction and Fatou's lemma](../FengWangKac/BoltzmannTransportMomentStep.lean) give the next moment from the preceding one. [MomentUniqueness.chaos](../FengWangKac/BoltzmannTransportMomentChaos.lean) uses this smaller uniqueness class.

### Entropy of each component and the initial trace

Take $G$ to be the centered Maxwellian of unit temperature. Write $D(h\mid G)=\int h\log(h/G)$, $D_0=D(f_0\mid G)$ and $V_0=\mathrm{Var}_{f_0}(\log(f_0/G))$. For $N\ge2$, every $t\ge0$, every event $B$ and every $\delta>0$, [the finite-particle comparison](../FengWangKac/BoltzmannEntropySupportEvent.lean) gives
$$
  F_N(t)(B)\le e^{N(D_0+\delta)}G^{\otimes N}(B)+\frac{V_0}{N\delta^2}.
$$
The estimate follows by comparison with a stationary multiple of $G^{\otimes N}$ and a variance bound on the initial excess. For a bounded nonnegative Lipschitz $C^2$ test $\psi$, the probability that its empirical mean exceeds $D_0+\log\int Ge^\psi+2\delta$ is [at most](../FengWangKac/BoltzmannEntropySupportTail.lean) $e^{-N\delta}+V_0/(N\delta^2)$.

At a fixed time $t$, let $h$ denote the random density in any de Finetti representation of a subsequential hierarchy. Inserting an additional particle label yields a [recursion](../FengWangKac/BoltzmannEntropySupportLimit.lean) for the moments of $X=\int\psi h$,
$$
  \mathbb E X^{k+1}\le (D_0+\log\textstyle\int Ge^\psi)\mathbb E X^k .
$$
The [resulting bound on $X$](../FengWangKac/BoltzmannEntropySupportHalfline.lean) holds for [all these tests simultaneously](../FengWangKac/BoltzmannEntropySupportGibbs.lean) almost surely. Smooth approximations of logarithmic tests then give [component_entropy](../FengWangKac/BoltzmannEntropySupportEntropy.lean),
$$
  D(h\mid G)\le D_0\quad\text{almost surely}.
$$
This controls each component outside a null set that may depend on $t$.

[Constrained path selection](../FengWangKac/BoltzmannEntropySupportSelect.lean) and [closure under strong convergence](../FengWangKac/BoltzmannEntropySupportClosed.lean) preserve these inequalities. If factorization fails at any positive time, [from_particles](../FengWangKac/BoltzmannEntropySupportWitness.lean) produces a competing trajectory $g$ satisfying $D(g_t\mid G)\le D_0$ for almost every $t$. The bound compares each time with the initial time. Monotonicity between arbitrary times does not follow from it.

For $p=(\gamma+4)/2$ the trajectory has the [quantitative initial trace](../FengWangKac/BoltzmannEntropySupportTrace.lean)
$$
 D(g_t\mid f_0)\le Kt^p,\qquad \|g_t-f_0\|_1\le\sqrt{2K}\,t^{p/2}
 \quad \text{for almost every }t\in(0,T].
$$
The finite constant $K$ may depend on $T$ and the integrated Fisher bound of the selected trajectory. To see this, set $d=\log(C/f_0)$ with $f_0(v)\le C e^{-a|v|^2}$. By conservation of energy and mass, [changing the reference density](../FengWangKac/BoltzmannEntropySupportBackground.lean) gives $D(g_t\mid f_0)\le\int d(g_t-f_0)$. For $\psi_\delta=d/(1+\delta d)$, $0<\delta\le1$, the [pair increment](../FengWangKac/BoltzmannEntropySupportDepthPair.lean) has absolute value at most
$$
 (3L+2L^2)(1+|v|^2+|w|^2)|v-w|\,|v'-v| .
$$
The [speed split](../FengWangKac/BoltzmannEntropySupportScale.lean) uses $|z|^{\gamma+2}\le r^{\gamma+2}(1+r^2|z|^{-2})$ for $z\ne0$. Hardy's inequality controls the inverse square, and [time integration](../FengWangKac/BoltzmannEntropySupportTime.lean) with $r=\sqrt t$ gives the stated power independently of $\delta$.

[EntropyUniqueness.chaos](../FengWangKac/BoltzmannEntropySupportChaos.lean) reduces uniform entropic chaos to uniqueness among conservative trajectories with all the preceding bounds. This uniqueness problem remains open for general supercritical data.

### Restarting entropy control at a rough slice

Suppose the specific entropy $H_N(s)$ relative to $u_s^{\otimes N}$ tends to zero at one time $s\ge0$, where $u$ denotes the positive representative of a viscosity limit. For $G$ as above and $D_s=D(u_s\mid G)$, every $\delta>0$ admits a $q>0$ such that for all $t\ge s$, all $N\ge2$ and every event $B$,
$$
 F_N(t)(B)\le e^{N(D_s+\delta)}G^{\otimes N}(B)
      +\frac{H_N(s)+1/N}{q}+e^{-Nq}.
$$
The constants can depend on the slice $u_s$. Its exponential velocity moment and cubic bound give a [small positive Rényi tilt](../FengWangKac/BoltzmannRenewalTilt.lean). [Comparison of likelihoods](../FengWangKac/BoltzmannRenewalCeiling.lean) controls the excess of $F_N(s)$ above the new threshold. The [order-preserving particle evolution](../FengWangKac/BoltzmannRenewalEvent.lean) then gives the displayed bound. No upper bound on $u_s$ is needed. At every fixed $t\ge s$, [later_entropy](../FengWangKac/BoltzmannRenewalSupport.lean) gives $D(h\mid G)\le D_s$ almost surely in any directing law of the limiting hierarchy.

[Shifting the hierarchy](../FengWangKac/BoltzmannRenewalShift.lean) to this time preserves the evolution equation. If factorization fails at $s+T$, [later_witness](../FengWangKac/BoltzmannRenewalWitness.lean) yields a weak trajectory $g$ on $(0,T]$ starting at $u_s$ and differing from $u_{s+\cdot}$ on a set of times of positive measure. It conserves the initial mass, momentum and energy, has all polynomial moments bounded on this interval, and satisfies $D(g_r\mid G)\le D_s$ for almost every $r$. It also satisfies
$$
 \operatorname*{ess\,lim}_{r\downarrow0}\|g_r-u_s\|_1=0,\qquad
 \operatorname*{ess\,lim}_{r\downarrow0}D(g_r\mid u_s)=0.
$$
For the [first limit](../FengWangKac/BoltzmannRenewalStrong.lean), choose one smooth bounded test almost attaining the entropy variational formula for $u_s$. Both densities are close in total variation to the same tilted Gaussian for small $r$. The [second limit](../FengWangKac/BoltzmannRenewalTrace.lean) uses the Gaussian floor of $u_s$, conservation and a [lower estimate for nonnegative tests](../FengWangKac/BoltzmannRenewalTail.lean).

[Renewal.chaos_of_local](../FengWangKac/BoltzmannRenewalChaos.lean) shows that it suffices to have one-sided local uniqueness in [this class](../FengWangKac/BoltzmannRenewalTrajectory.lean) after each positive time. In fact, if uniform entropic chaos fails, there exists $s>0$ with entropy chaos at every time in $[0,s]$ and competing trajectories on arbitrarily short intervals to its right. The proof uses [pair convergence only up to the endpoint](../FengWangKac/BoltzmannPairLimitUpper.lean) and [closure of a half-open interval of chaotic times](../FengWangKac/BoltzmannRenewalPrefix.lean).

### A sufficient stability condition on the reference solution

For $0<\nu<1$, [Rows.chaos](../FengWangKac/BoltzmannHSUbdChaos.lean) gives uniform entropic chaos from a time-integrable bound uniform in the fixed partner velocity, for all sufficiently fine collision cutoffs at almost every time. One [sufficient potential estimate](../FengWangKac/BoltzmannHSUbhCriterion.lean) takes $A=-2-\gamma>0$, $A\le b_0\le 2A$ and $\nu<2-2A/b_0$. On each finite time interval one needs $K<\infty$ and a positive function $Z$ with $Z^A$ integrable such that for almost every $t$,
$$
 \sup_w\int |z|^{-2-b_0} f_t(w-z)\,dz\le K Z(t)^{b_0}.
$$
In particular, when $\nu<\min(1,2(\gamma+3))$, [PeakControl.chaos](../FengWangKac/BoltzmannHSUbiChaos.lean) applies if $\|f_t\|_\infty$ has a majorant $Z$ of this integrability. These sufficient conditions involve only the reference limit.

### Uniform chaos starting at a positive time

Let $0<s<t$ and assume $H_N(s)\to0$. The [interval theorem](../FengWangKac/BoltzmannWindowWeak.lean) gives an equivalence between the following two properties.

* The two-particle marginals converge to $u_r^{\otimes2}$ against every bounded continuous test for almost every $r\in(s,t)$.
* Both $\sup_{s\le r\le t}H_N(r)$ and, for each fixed $k$, $\sup_{s\le r\le t}\|F_{N,k}(r)-u_r^{\otimes k}\|_1$ tend to zero.

It uses no assumptions on chaos before $s$. [Gluing entropy production on subintervals of $[s,t]$](../FengWangKac/BoltzmannHSUvGluing.lean) gives the entropy drop relative to a thermal reference. The initial entropy against this reference has the correct limit by the hypothesis at $s$. Thus [pair convergence](../FengWangKac/BoltzmannPairLimitUpper.lean) implies entropic chaos at almost every intermediate time. To include both endpoints, let particle number tend to infinity along a sequence of times converging to $r\in[s,t]$. For $r>s$ one can [approach from the left](../FengWangKac/BoltzmannWindowJoint.lean) through chaotic times. At $r=s$ one uses the hypothesis itself. The comparison against a fixed smooth approximation to $u_r$ then controls this joint limit. [Compactness and the symmetric Pinsker inequality](../FengWangKac/BoltzmannWindowUniform.lean) finish the proof.

For all $0<\nu<1$, if $u$ is locally essentially bounded at every time of $[s,t)$, then [Renewal.regular_interval](../FengWangKac/BoltzmannRenewalWindow.lean) gives both uniform conclusions on **$[s,t]$**. The right endpoint may be singular. For $\gamma+\nu\le -2$, finite essential height on the single slice at $s$ already gives such an interval of positive duration by the slice regularity criterion.

For every $\sigma=-2-\gamma-\nu>0$, [the first possible loss](../FengWangKac/BoltzmannRenewalLocation.lean) requires a singular slice with infinite weak $L^1$ norm of the height to the power $-\gamma-2$ on every right neighborhood. One-sided uniqueness at singular times suffices for uniform entropic chaos. At $\gamma+2\nu=-2$ this reduces the uniqueness question to a closed null set of starting times.

### Velocity regularity on bounded strips

Suppose a viscosity limit has a common essential upper bound on $[s_0,T]$, with $s_0\ge 0$. For $0<\nu<1$, [Spatial.beyond](../FengWangKac/BoltzmannSpatialAbove.lean) gives an exponent $\nu<\alpha<1$ depending only on $\gamma,\nu$. For each $s_0<s\le T$ there is a constant $M$ such that the representative obtained from cone averages satisfies
$$
 0\le u_t(x)\le M,\qquad |u_t(x)-u_t(y)|\le M|x-y|^\alpha
 \quad (s\le t\le T,\ x,y\in\mathbb R^3).
$$
The estimate is uniform over the entire velocity space. The argument needs the upper bound on the initial strip. Whether such strips cover all positive times for general strictly supercritical data remains open.

At a fixed time, write $f$ for the density and assume a Hölder estimate of order $0\le\delta\le\nu$. [The initial step](../FengWangKac/BoltzmannSpatialRepresentatives.lean) uses the bounded representative with $\delta=0$. Write $D(x)=\int\psi(v-x)f(v)\,dv$, where $\psi$ is the difference of two unit-height cones of radius $r$ with centers at distance at most $r$. In moving frames let $z$ denote the relative velocity, $J$ the radius and frame, $\theta$ the scattering angle, and $k$ the velocity increment. Replacing $f(v-z)$ by $f(x-z)$ in the tested equation yields the [frozen translation term](../FengWangKac/BoltzmannSpatialWeak.lean)
$$
 \int |z|^\gamma f(x-z) [D(x-k)-D(x)]\,d\mu_0(J)\,d\beta(\theta).
$$
Here $\mu_0$ projects to Lebesgue measure under $J\mapsto z$. For $\nu<q\le 1$ and $0<R\le 1$ the [absolute error](../FengWangKac/BoltzmannSpatialCommutator.lean) is bounded by a constant times
$$
 r^3\left(r^{\delta-q}R^{3+\gamma+q}+R^\gamma\right).
$$
The first term follows from the Hölder modulus for $|z|<R$. The second uses the Fisher translation and rotation bounds on [both the incoming and outgoing supports](../FengWangKac/BoltzmannSpatialTranslation.lean).

For a difference of cones one can [transfer the translation](../FengWangKac/BoltzmannSpatialSigned.lean) to the product $f(v)(f(v-z)-f(x-z))$ before taking absolute values. The [fixed-angle bound](../FengWangKac/BoltzmannSpatialPairing.lean) becomes $C r^{3+\delta}$, uniformly in $\theta$. In the previous estimate the outer part costs $C r^3 R^\gamma\theta$ at fixed angle. Since $R^\gamma\ge 1$, taking the better of the two bounds and using $\min(\theta,r^\delta)\le \theta^q r^{\delta(1-q)}$ gives the [integrated error](../FengWangKac/BoltzmannSpatialFraction.lean)
$$
 C r^3\left(r^{\delta-q}R^{3+\gamma+q}+R^\gamma r^{\delta(1-q)}\right).
$$

At a maximum of $D$, the frozen integrand is nonpositive. For $1+|x|\le X$ the Gaussian lower bound supplies a positive part of the partner density, supported in a ball of radius $1/2$ at distance at least one from $x$. On $Kr<\theta\le 2Kr$, the distribution of $k/\sin(\theta/2)$ under this part has a [uniformly Lipschitz density](../FengWangKac/BoltzmannSpatialShadow.lean) after factoring out a constant times $X^{-3}$. Averaging over the subgroup fixing the kick direction and [coupling neighboring directions](../FengWangKac/BoltzmannSpatialOrbit.lean) gives the Lipschitz estimate. The two cones differ by a translation of size at most $4/K$ in the rescaled variable. After subtracting the constant density $f(x)$, the [return integral](../FengWangKac/BoltzmannSpatialReturn.lean) is bounded by a constant times
$$
 X^3 K^{-1}r^3(XKr)^\delta.
$$
When this is sufficiently small compared with $D(x)$, the [negative contribution](../FengWangKac/BoltzmannSpatialDamping.lean) has magnitude at least a constant times $X^{-3}(Kr)^{-\nu}D(x)$.

[Polynomial moments](../FengWangKac/BoltzmannSpatialLocation.lean) localize every maximum above $r^{3+\delta+\eta}$ to $1+|x|\le r^{-\eta}$. Take $X=r^{-\eta}$, $K=r^{-k}$ and $R=r^a$. The [choice of powers](../FengWangKac/BoltzmannSpatialScales.lean) gives the same $\eta>0$ for all $0\le\delta\le\nu$, including $\delta=\nu$. After any [positive waiting time](../FengWangKac/BoltzmannSpatialWaiting.lean) the cone differences are bounded by $r^{3+\delta+\eta}$ at every sufficiently small scale. Passing from cone averages to their limits and [iterating](../FengWangKac/BoltzmannSpatialIteration.lean) reaches $\nu$. One further step gives $\alpha=\nu+\eta$.

**The equation on regular intervals.** Let $g_t$ denote the representative obtained from cone averages. [Spatial.closed_intervals](../FengWangKac/BoltzmannSpatialPointInterval.lean) applies to every compact interval of positive regular times, including both endpoints. The absolute collision integral $Q_t=Q(g_t,g_t)$ exists at every velocity and $\partial_t g_t=Q_t$ pointwise. With $\rho=\alpha-\nu$, the [estimates](../FengWangKac/BoltzmannSpatialPointBounds.lean) hold uniformly over all velocities and times in the interval,
$$
 |g_t(x)-g_s(y)|\le C (|x-y|^\alpha+|t-s|),\qquad
 |Q_t(x)-Q_s(y)|\le C\max\{|x-y|^\rho, |t-s|^{(1-\nu)\rho/(3+\rho)}\}.
$$
There is a single Gaussian lower bound on all positive regular times. At fixed scattering angle the [absolute integral](../FengWangKac/BoltzmannSpatialPointExchange.lean) over spins is bounded by $C\theta^\alpha$ and translating by $h$ costs at most $C|h|^\alpha$ for $|h|\le1$. Integration of the minimum gives the [exponent $\alpha-\nu$](../FengWangKac/BoltzmannSpatialPointSharp.lean) without a further loss. The resulting estimate gives uniform convergence of the derivatives of the cone averages, which [identifies the time derivative](../FengWangKac/BoltzmannSpatialPointTrace.lean).

To apply this regularity to [local comparison](../FengWangKac/BoltzmannSpatialControl.lean), split the velocity increment at relative speed $\rho=\theta^a$. The [integrated row bound](../FengWangKac/BoltzmannSpatialSplit.lean) at a fixed angle is controlled by
$$
 \theta^{(1+a)\delta+a(3+\gamma)}
 +\theta+\theta^{1+a(2\gamma+2)} .
$$
For $0<a<(1-\nu)/4$ and $\nu/(1+a)<\delta<\nu$ all three powers exceed $\nu$. This [controls the angular integral](../FengWangKac/BoltzmannSpatialRows.lean) on every compact positive regular interval. Applying the result on each $[s,r]$ with $r<t$ proves the interval assertion above.

### Weighted comparison with an integrable potential

A separate sufficient condition uses $\nu(1-\nu)<2(\gamma+3)$. Take $\sigma\le p\le 2\sigma$, $p<1-\nu$, $\nu<2-2\sigma/p$. These inequalities are compatible by the [exponent selection](../FengWangKac/BoltzmannWeightedRowPrice.lean). Let $H(r)$ denote the integrable function `WeightedEndpoint.major 0` for the chosen approximating sequence. Up to a fixed constant it controls the translated Fisher integral with weight $|v-w|^{-\nu}$ along an unbounded set of approximation indices at almost every time. Let
$$
 \sup_w\int |z|^{-2-\nu-p}u_r(w-z)\,dz\le P(r),\qquad P(r)>0.
$$
At relative speeds at least $\rho$, [Young's inequality](../FengWangKac/BoltzmannWeightedRowSlope.lean) pairs this Fisher weight with the density weight $|z|^{2\gamma+2+\nu}$. For scattering angle $\theta$ the [two contributions](../FengWangKac/BoltzmannWeightedRowLimit.lean) to the absolute velocity increment are bounded up to constants by
$$
 \rho^{p-\sigma} P(r)+\theta\left(\lambda H(r)+
        \lambda^{-1}\rho^{p-2\sigma}P(r)\right).
$$
Choose $L=(P/H)^{1/p}$, $\rho=L^{-1}\theta^{2/p}$ and $\lambda=L^\sigma\theta^{1-2\sigma/p}$. The angular power is now $2-2\sigma/p>\nu$. The [integrated comparison](../FengWangKac/BoltzmannWeightedRowControl.lean) applies whenever $H^{1-\sigma/p}P^{\sigma/p}$ is integrable on the interval. On a [bounded strip](../FengWangKac/BoltzmannWeightedRowBounded.lean), $P$ can be taken constant.

### A punctured integral on the critical potential line

Fix $0<q<1$ and $\alpha=-\gamma-\nu q$ with $-\gamma-\nu\ge2$.
For $s>0$ consider a nonnegative integrable envelope $Z$ on $(s,s+\tau]$
for some $\tau>0$. Require that for almost every $t$ and all $x$,
the following integral exists and satisfies
$$
\int u_t(v)|v-x|^{-\alpha}\,dv\le Z(t).
$$
Define $I_n=\int_{s+2^{-n}}^{s+\tau} Z(t)(t-s)^{-q}\,dt$
for large $n$. If $s$ is singular, then
[$I_n>c n^p$](../FengWangKac/BoltzmannRightPowerDini.lean) for some
$p,c>0$ and all sufficiently large $n$. The constants are independent of
$s$ and $Z$ for a fixed solution and window length. The same lower bound
holds at $q=1$ and even for envelopes of just the normalized cap masses
$Y_t(r_i) r_i^{-\alpha}$ for all dyadic radii.

For $0<q<1$, [regularity at $s$](../FengWangKac/BoltzmannRightPowerCriterion.lean)
is equivalent to finding one such window and potential envelope for which,
for every $c,p>0$, arbitrarily large $n$ satisfy $I_n\le c n^p$.
[Integrability up to $s$](../FengWangKac/BoltzmannRightPowerTest.lean)
suffices. At a regular time one can take $Z$ constant on a short window.
Under the sphere gap and datum hypotheses this yields
[global continuation and uniform chaos](../FengWangKac/BoltzmannRightPowerGlobal.lean).
For chaos in the strict range, it suffices to check the test at positive
times up to which pointwise entropic chaos holds, allowing $q$ to vary.
When $0<\sigma=-2-\gamma-\nu<\nu$, taking $q=\sigma/\nu$ gives the
[physical endpoint order $2+\nu$](../FengWangKac/BoltzmannRightPowerPotential.lean).
The available integral estimate for that order controls $Z$ without the
additional weight $(t-s)^{-q}$. The weighted test remains conditional.

**Proof of the growth bound.** Use the pressure levels $K_i$ and intervals
$(s+\theta a_i,s+a_i]$ below with $d\le1$. On these intervals,
$r_i^{-\nu q}\le K_i^{-q}(t-s)^{-q}$. Thus the
[pressure iteration](../FengWangKac/BoltzmannRightPowerIterate.lean)
charges $K_{i+1}^q-K_i^q$ at most a constant times the weighted integral
on the corresponding interval. Until the levels reach
$M_n=(n\log 2)^\eta$, the first $n$ intervals begin at lags at least
$\theta d r_n^\nu/M_n$, which [exceed $2^{-n}$](../FengWangKac/BoltzmannRightPowerPuncture.lean)
for large $n$ since $\nu<1$. The pressure obstruction at $s$ forces
$1+C I_n>M_n^q$. This gives the claimed bound with $p=\eta q$.

### The critical time integral on a right cone

Let $\kappa=-\gamma-\nu\ge2$, $b=\kappa+\nu=-\gamma<3$, $r_i=2^{-i}$,
and $Y_t(r)$ be the supremum of the integrals of the quadratic cap of
radius $r$ against $u_t$, over all centers. For $s>0$ fix a length $\tau>0$.
An envelope $Z_n$ is a nonnegative integrable function on $(s,s+\tau]$
such that for almost every $t$,

$$
Y_t(r_i)\le Z_n(t)r_i^b
\quad (0\le i<n,\quad t-s\le\tau r_i^\nu).
$$

At **every singular time** $s$, there is a
[logarithmic lower bound](../FengWangKac/BoltzmannRightEndDivergence.lean)
$\int_s^{s+\tau} Z_n > c\log n$ for all sufficiently large $n$ and
all envelopes. Here $c>0$ can be chosen independently of $s$.
At a regular time some $\tau$ permits one constant for every $n$.
Thus regularity is [equivalent](../FengWangKac/BoltzmannRightEndCriterion.lean)
to the existence of one integrable envelope for all scales. It is
also equivalent to arbitrarily small logarithmic coefficients along a
subsequence, with the envelope allowed to vary with $n$. One can replace
the cap by the mass of a closed ball, since the cap integral is bounded
by that mass and every ball mass is at most $128Y_t(r)$.

**Why a logarithm appears.** If the pressure truncated at $r_i$ is at
most $K_i$, the [cap drift](../FengWangKac/BoltzmannRightEndDrift.lean)
is bounded below by $-C K_i r_i^{-\nu}Y_t(r_i)$. Start at $K_0=1$
and set $a_i=d r_i^\nu/K_i$ with $0<d\le\tau$ and $2Cd\le1$.
Put $\theta=2^{-\nu}$. Every cap maximum on $[s,s+\theta a_i]$
is at most [twice any later maximum](../FengWangKac/BoltzmannRightEndHold.lean)
on $(s+\theta a_i,s+a_i]$. Charge the increase in pressure when the
radius is halved to this latter interval. With $C'$ independent of $i,n$,
the [recursion](../FengWangKac/BoltzmannRightEndIterate.lean) is
$$
K_{i+1}=K_i\left(1+C'\int_{s+\theta a_i}^{s+a_i}Z_n(t)\,dt\right).
$$
Since $a_{i+1}\le\theta a_i$, these intervals are disjoint.
Thus $\log K_n\le C'\int Z_n$. The
[pressure obstruction](../FengWangKac/BoltzmannTraceLocalLogGlobal.lean)
at $s$ forces $K_n>(n\log 2)^\eta$ for a fixed $\eta>0$.

**Other observations.** In the following versions, use positive
measurable envelopes $Z$ and test the integral of $\min(Z,2^{nb})$.
Arbitrarily small coefficients of $\log n$ along a subsequence suffice.

* [Local high levels](../FengWangKac/BoltzmannRightEndLevelCriterion.lean).
  For $p>1$, on the stated radii and times it suffices to have
  $M^p|\overline B(x,r_i)\cap\{u_t>M\}|
  \le Z(t)^p r_i^{3+(b-3)p}$ for every $x$ and $M\ge Z(t)r_i^{b-3}$.
* [The exact weak velocity endpoint](../FengWangKac/BoltzmannRightEndLorentzCriterion.lean).
  For $p=3/(3+\gamma)$ one may use the single high-level estimate
  $M^p|\{u_t>M\}|\le Z(t)^p$ for $M\ge Z(t)$ on the right interval.
  In particular an integrable weak norm suffices. An arbitrary finite
  weak $L^1$ time norm is outside this result.
* [Fisher energy and translations](../FengWangKac/BoltzmannRightEndFisher.lean).
  For $Z\ge1$ on the tested cone require either
  $\int_{B_{4r_i}(x)} |G_t|^2\le Z(t)r_i^{b-2}$ or
  $\int_{B_{r_i}(x)}|\sqrt{u_t(v-z)}-\sqrt{u_t(v)}|^2\,dv\le Z(t)r_i^b$
  for all $x$ and $|z|\le r_i$. The proof uses only coarser dyadic
  radii in the [translation argument](../FengWangKac/BoltzmannRightEndShifts.lean).

The [mass](../FengWangKac/BoltzmannRightEndGlobal.lean),
[weak velocity](../FengWangKac/BoltzmannRightEndLorentzGlobal.lean)
and [Fisher](../FengWangKac/BoltzmannRightEndFisherGlobal.lean) criteria
give global classical continuation when tested at all positive times.
For time-uniform entropic chaos in the strictly supercritical range,
it suffices to test at times $s$ up to which pointwise chaos holds.
The hypotheses do not yet follow from the original data alone.

### A one-sided criterion for singular times

Let $A=-2-\gamma$, $\sigma=A-\nu>0$ and $\kappa=2+\sigma$. For the chosen viscosity limit $u$, the following conditions are equivalent.

1. The classical solution is global, agrees with $u$ on every time slice up to velocity null sets, and satisfies the quantitative conclusions, including uniform entropic chaos.
2. For every $s>0$ there is a $t>s$ and a positive measurable majorant $Z(r)\ge\|u_r\|_\infty$ almost everywhere on $(s,t]$ such that
   $$
   \sup_{\lambda>0}\lambda\,|\{r\in(s,t]:Z(r)^A>\lambda\}|\le\varepsilon_* .
   $$
3. At each $s\ge0$ the same estimate holds for arbitrarily small positive thresholds, with $t$ and $Z$ allowed to depend on the threshold.
4. For every $s\ge0$, the essential right limit of $(r-s)\|u_r\|_\infty^A$ is zero.

[RightPeak.small_iff](../FengWangKac/BoltzmannRightPeakClassical.lean) supplies a **single** $\varepsilon_*>0$ for condition 2. The proof of [weak_iff and decay_iff](../FengWangKac/BoltzmannRightPeakGlobal.lean) applies throughout the strict supercritical range. At a finite first loss of classical regularity the estimate in condition 2 must fail on **every** right interval. Proving it from the initial hypotheses for general data remains open.

**Proof of the mass estimate.** Choose $p,q,\theta,\delta$ with
$$
 \sigma<p<1,\qquad A<q<1,\qquad
 pq<\theta<\sigma,\qquad \delta=A-\theta>\nu.
$$
These [choices](../FengWangKac/BoltzmannRightPeakPowers.lean) are possible since $0<A<1$. For a center $w$, radius $r>0$ and time $y$, put
$$
 J_y(w,r)=\int e^{-|v-w|/r}u_y(v)\,dv,\qquad X_y(w,r)=J_y(w,r)/(C_0r^2),
$$
where $C_0=\max(1,2I(f_0))$. [Hardy's inequality](../FengWangKac/BoltzmannRightPeakHardy.lean) gives $0\le X\le1$. Fix the interval $(s,T]$ in condition 2. For $\rho>0$ [select a point](../FengWangKac/BoltzmannRightPeakChoice.lean) attaining at least half the supremum over all $s\le y<T,w,r$ of
$$
 \frac{(T-y)^{1/A} X_y(w,r)}{\max(\rho,r)^p}.
$$
Suppose the supremum is large. At the selected point write $X=X_y(w,r)$ and $a=r/X$. There is [room](../FengWangKac/BoltzmannRightPeakRoom.lean) for the interval $[y,y+Ka^A]$ inside the first half of $[y,T]$, with $K$ fixed below. On this interval [comparison of the ratios](../FengWangKac/BoltzmannRightPeakCompare.lean) and [interpolation](../FengWangKac/BoltzmannRightPeakInterpolation.lean) give
$$
 J_z(w,r)\le C Xr^2,\qquad
 \int_{B_R(x)} u_z\le C X^q R^2\max(1,R/r)^{pq}
$$
for every $x$ and $R>0$.

Set $\ell=r/\max(1,aZ(z))$. The [distribution of $\ell/|v-x|$](../FengWangKac/BoltzmannRightPeakVelocity.lean) under $u_z$ has tail bounded by $CX^q\ell^2 L^{-(2+pq)}$ at levels $L\le1$ and by $CX^q\ell^2 L^{-3}$ at $L\ge1$, using the height bound for the latter. [Integration](../FengWangKac/BoltzmannRightPeakScale.lean) at power $2+\theta$ yields
$$
 \sup_x\int |v-x|^{-2-\theta}u_z(v)\,dv
 \le C X^q r^{-\theta}(1+(aZ(z))^\theta).
$$
The [collision bound](../FengWangKac/BoltzmannRightPeakFlux.lean) uses the angular moment of order $\delta$. Since $\theta<A$, a [second integration of distribution tails](../FengWangKac/BoltzmannRightPeakTime.lean) controls the time integral of $1+(aZ)^\theta$ by $C K a^A$ when $\varepsilon_*\le K$. The resulting [drop of $J$](../FengWangKac/BoltzmannRightPeakDrop.lean) on the interval is at most $C K X^{q-A}Xr^2$. Choose $K$ so this is at most $Xr^2/4$. For sufficiently small $\varepsilon_*$ the weak estimate also [selects a later time](../FengWangKac/BoltzmannRightPeakSelect.lean) with $J\le Xr^2/4$, contradicting the initial $J\ge Xr^2$. The bound on the supremum is independent of $\rho$. Taking $\rho=r$ gives [ball mass growth](../FengWangKac/BoltzmannRightPeakWeak.lean) with exponent $2+p>\kappa$ at $s$.

**Earlier argument using the null set.** In the intermediate range $0<\sigma<\nu$, at every $s>0$ each of conditions 2–4 tested at $s$ alone [characterizes regularity at $s$](../FengWangKac/BoltzmannRightPeakLocal.lean). Equivalently, $u_s$ has [finite essential height](../FengWangKac/BoltzmannSliceBoundSingular.lean), or satisfies the [single weighted inverse moment test](../FengWangKac/BoltzmannSliceBoundCriterion.lean). This includes singular times after the first one. The essential step is a [uniform peak drift bound](../FengWangKac/BoltzmannSliceBoundDrift.lean) for the approximating equations, valid below each fixed stopping height. A [moving barrier](../FengWangKac/BoltzmannSliceBoundBarrier.lean) propagates a bounded slice across the interval of improved ball growth. Thus any burst despite a good terminal trace would [persist throughout a preceding interval](../FengWangKac/BoltzmannSliceBoundPersistence.lean), contradicting the nullity of the burst set in this parameter range.

For all $\sigma>0$, a first failure of entropic chaos would force [simultaneous obstructions](../FengWangKac/BoltzmannRenewalSimultaneous.lean) at the same positive time for every viscosity sequence converging to $u$. These include a burst, failure of the [one-sided gradient test](../FengWangKac/BoltzmannRenewalWeakGradient.lean), and competing weak trajectories. For $0<\sigma<\nu$ this time belongs to the compact singular set of Hausdorff dimension at most $\sigma/\nu$.

#### A finite weak norm under a strict spherical gap

Assume $\gamma^2<4\Lambda$ in the angular inequality. The same four conditions are then equivalent to a fifth one.

5. For each $s>0$ the supremum in condition 2 is **finite** on some interval $(s,t]$.

Both the bound and $t$ may depend on $s$. The [global equivalence and chaos theorem](../FengWangKac/BoltzmannRightPeakStrict.lean) hold for every $\sigma>0$. At a [first loss of classical regularity](../FengWangKac/BoltzmannRightPeakGain.lean) the supremum diverges on every right interval. The [pointwise equivalence](../FengWangKac/BoltzmannSuperlevelTemporal.lean) gives this divergence at every singular time for $\sigma>0$. The next argument treats equality as well.

To prove the strengthening, write $F=u(v)u(v_*)$, let $F'$ denote the postcollisional product and put
$$
 D(u)=\int |v-v_*|^{-2}\frac{(F-F')^2}{F+F'}\,d\mu_{b,\gamma},
$$
where $\mu_{b,\gamma}$ is the full collision measure. A [positive margin](../FengWangKac/BoltzmannRightPeakMargin.lean) $a$ in $\gamma^2+a\le4\Lambda$ survives along all sufficiently late approximations, with the exponents and angular constants of those approximations. The [Fisher inequality](../FengWangKac/BoltzmannMismatchIntegrated.lean) and [two applications of Fatou's lemma](../FengWangKac/BoltzmannRightPeakBudget.lean) give $\int_0^\infty D(u_t)\,dt\le 2I(f_0)/a$ for the positive representative.

For any $\eta>0$ and $\nu<\delta<A$, the [forward and reverse collision terms](../FengWangKac/BoltzmannRightPeakReverse.lean) give the following bound for the decrease of $J$ over $[s,t]$ with $t-s\le Hr^A$.
$$
 J_s(w,r)-J_t(w,r)
 \le r^2\left(k_\eta\int_s^t D(u_y)\,dy+C_\delta\eta H\right).
$$
Indeed, for $F\ge F'$ and $z=|v-v_*|/r>0$ one has [either](../FengWangKac/BoltzmannRightPeakTrade.lean) $(F-F')z^\delta\le\eta z^A F$ or $z^2(F+F')\le k_\eta(F-F')$. In the first case the angular moment of order $\delta$ and the [Hardy estimate](../FengWangKac/BoltzmannRightPeakMixed.lean) control the loss. In the second case the quadratic defect bounds the loss. First choose $\eta$ small at fixed $H$, then use absolute continuity of the integral. On bounded time intervals the [loss is uniformly $o(r^2)$](../FengWangKac/BoltzmannRightPeakPersist.lean).

Fix an interval $(s,T]$ as in condition 5. Given $c>0$, choose $H$ so large that every interval $(y,y+Hr^A]\subset(s,T]$ contains a time with height at most $c/r$. The [preceding estimate](../FengWangKac/BoltzmannRightPeakFinite.lean) now gives $X_y(w,r)\to0$ uniformly in $w$ and $s\le y\le T'<T$. In the selection argument above one can take $K$ large enough for the given finite weak norm. A large ratio would force $CKX^{q-A}>1/4$, hence [a fixed positive lower bound on the radius](../FengWangKac/BoltzmannRightPeakMaximum.lean). This bounds the ratio independently of $\rho$ and yields the required gain in the ball exponent.

#### A finite weak norm for the full spherical range

[RadialTrace.finite_iff](../FengWangKac/BoltzmannRadialTraceGlobal.lean) proves that conditions 1–4 above are equivalent to condition 5 under the original inequality $\gamma^2\le4\Lambda$. In particular $\gamma^2=4\Lambda$ is allowed. At a finite first loss $s$ of classical regularity, for **every** $T>s$,
$$
 \sup_{\lambda>0}\lambda\,\big|\{t\in(s,T]:\|u_t\|_\infty^A>\lambda\}\big|=\infty
$$
in the sense that no positive measurable majorant has finite weak norm on that interval. The [same obstruction](../FengWangKac/BoltzmannSuperlevelTemporal.lean) holds at every singular time for all $\sigma>0$. These are necessary conditions on a hypothetical singularity. Excluding it directly from the initial bounds is still open.

**The radial estimate.** On a fixed shell of relative speed $z>0$ let $F$ and $G$ be the values of the two-particle product before and after scattering. Write $C$ and $C'$ for the components of the respective differences of the two logarithmic gradients along the corresponding relative directions. Put $d(a,b)=(a-b)/(a+b)$. The [radial square](../FengWangKac/BoltzmannRadialCost.lean) retained in the Fisher estimate is
$$
 \mathcal R=\min\left\{\frac{(F-G)^2}{z^2(F+G)},\
 \frac{F+G}{4}\left(C'-C-\frac{2\gamma}{z}d(F,G)\right)^2\right\}.
$$
The [time integral](../FengWangKac/BoltzmannRadialIntegrated.lean) of $\int\mathcal R\,d\mu_{b,\gamma}$ for a regular solution is bounded by $2I(f_0)$. Taking the [lower limit at each time](../FengWangKac/BoltzmannRadialTraceMeter.lean) along the regular approximations gives a nonnegative integrable function $B$.

For three positive values the identity
$$
 d(a,c)+d(c,b)-d(a,b)=d(a,c)d(c,b)d(a,b)
$$
gives an [obstruction to three separated values](../FengWangKac/BoltzmannRadialCycle.lean), since differences of $zC/(2\gamma)$ add exactly. Divide a scattering arc into $m$ equal subarcs. If $G<(1-4\eta)F$ with $0<\eta\le 1/4$, the [first crossing argument](../FengWangKac/BoltzmannRadialChain.lean) bounds $F$ by $C_\eta$ times the sum of the squared increments of $\sqrt F$ and the quantities $z^2\mathcal R$ for the triangles formed by the two endpoints and each division point. The [angular contraction estimate](../FengWangKac/BoltzmannRadialTraceDilation.lean) controls the triangle terms. The [mean squared increment](../FengWangKac/BoltzmannRadialTraceAverage.lean) is quadratic in the subarc length, so summation leaves a factor $1/m$.

For relative speeds $z\le R$ this gives the [integrated bound](../FengWangKac/BoltzmannRadialTraceIntegrated.lean), passed to the limit by [Fatou's lemma](../FengWangKac/BoltzmannRadialTraceEnvelope.lean),
$$
 \int_{z\le R}\theta^A(F-G-4\eta F)_+\,d\mu_{b,-2}
 \le \frac{C_{\eta,b}}{m}R^2 I(f_0)^2+C_{\eta,b}m R^{-\gamma}B(t).
$$
Choose $R=Lr$. For larger speeds use the angular power $\delta<A$ and choose $L$ with $L^{\delta-A}\le\eta$. After fixing $L$, choose $m$ large. This gives the [same uniform little-o loss](../FengWangKac/BoltzmannRadialTracePersistence.lean) as in the strict case. The proof uses only the integrability of $B$ in time. It does not require uniform absolute continuity in time of the approximating dissipations.

#### Averaging over scales of concentration

[MassTime.test_iff](../FengWangKac/BoltzmannMassTimeGlobal.lean) gives another equivalent test throughout $\sigma=A-\nu>0$, including $\gamma^2=4\Lambda$. It only uses masses over intervals of time. Fix $s>0$, let $r_n=2^{-n}$ and put
$$
 J_t(w,R)=\int e^{-|v-w|/R}u_t(v)\,dv .
$$
Choose $T>s$ and $A\le b_*<1$. For $R\in[r_{n+1},r_n]$ consider every interval $[\tau,\tau+h]\subset[s,T]$ with $h>0$ on which
$$
 \forall t\in[\tau,\tau+h]\quad\exists w\in\mathbb R^3\qquad
 X R^2\le e J_t(w,R).
$$
The level $X>0$ is fixed on the interval. The center may vary freely with time. The [condition on this scale](../FengWangKac/BoltzmannMassTimeIntervals.lean) is $hX^{b_*}\le P_n R^A$ for all these choices. The [test](../FengWangKac/BoltzmannMassTimeTransfer.lean) at $s$ requires some $T,b_*$ and nonnegative costs with
$$
 \sup_{N\ge1}N^{-1}\sum_{n=0}^{N-1}P_n<\infty .
$$
At a first finite loss the test fails for every choice of $T$ and $b_*$. For every $\sigma>0$ it [detects every singular time](../FengWangKac/BoltzmannSuperlevelTemporal.lean). A [finite weak norm](../FengWangKac/BoltzmannMassTimeWeak.lean) gives constant costs at $b_*=A$. The implication from the averaged bound uses the following argument.

Choose $\sigma<p<1$, $b_*<q<1$ with $pq<\sigma$ and put $a=A-pq$. Let $Y_t(R)$ be the maximum over translations of the mass tested by $(1-|v|^2/R^2)_+$. For $r=r_{n+1}$ suppose $Y_t(\rho)\le K\rho^{2+p}$ for $2r\le\rho\le1$, $K\ge1$, on $[s,s+D(2r)^a]$, where $D=2^a/(2^a-1)$. On $r\le R\le2r$ write $X=KR^p$. Monotonicity gives the same bound at a cost of a factor eight. [Interpolation with Hardy's inequality](../FengWangKac/BoltzmannMassTimeBall.lean) gives the ball bound $C X^q\rho^2(\rho/R)^{pq}$ for $\rho\ge R$. Thus the [exterior potential](../FengWangKac/BoltzmannMassTimeFrequency.lean) of order $2+\sigma$ outside $4R$ is at most $C X^q R^{-\sigma}$.

For $X\le1$ the [peak drift estimate](../FengWangKac/BoltzmannMassTimeDrift.lean) gives $-\partial_tY_t(R)\le C X^{1+q}R^{2-A}$ almost everywhere. A crossing of $XR^2$ before $s+Dr^a$ [persists at half level](../FengWangKac/BoltzmannMassTimeHold.lean) for $dR^A/X^q\le R^a$, with $d>0$ independent of $K$. Hence $P_n\ge d2^{-b_*}X^{b_*-q}$. For any fixed $M$, this excludes small $X$ whenever $P_n\le M$. At larger $X$ the [radial dissipation argument](../FengWangKac/BoltzmannMassTimeLarge.lean) excludes the crossing for all sufficiently large $n$, since the mass would persist on arbitrarily large fixed multiples of $R^A$. This [propagates the same constant](../FengWangKac/BoltzmannMassTimeStep.lean) down one scale on the shorter interval.

Each excluded scale with $P_n>M$ costs at most a factor eight. If the means are bounded by $B$, at most $BN/M$ of the first $N$ scales are excluded. Choosing $3B/M<p-\sigma$ leaves a [power strictly above $2+\sigma$ at the initial slice](../FengWangKac/BoltzmannMassTimeGrowth.lean). The [iteration](../FengWangKac/BoltzmannMassTimeIterate.lean) also permits exceptions of sufficiently small positive upper density with no bound on their costs. The open step for unrestricted initial data is to prove suitable concentration estimates from the equation.

#### Concentration on a closed interval

Take $0<s<T$ and use the interval test above on $[s,T]$, with any fixed $A\le b_*<1$. The following are [equivalent](../FengWangKac/BoltzmannMassLeftClosed.lean).

1. Every time in $[s,T]$ is regular, including both endpoints.
2. There exist nonnegative costs $P_i$ for the interval test with
   $$
   \liminf_{n\to\infty}\frac1n\sum_{i<n}P_i<\infty .
   $$

If even one time in $[s,T]$ is singular, the means [tend to infinity](../FengWangKac/BoltzmannMassLeftDiverge.lean) for every admissible sequence. The estimate on an arbitrary subsequence of prefix lengths works in [both time directions](../FengWangKac/BoltzmannMassLeftSides.lean). For a regular interval, compactness supplies a uniform height bound. The exponential average then forces $X\le CR$, sufficient since $b_*\ge A$. One can also [test on the left alone](../FengWangKac/BoltzmannMassLeftCriterion.lean) to deduce global regularity or uniform entropic chaos.

**Backward persistence.** Choose $(1+b_*)/2<q<1$ and $\sigma<p<1$ with $pq<\sigma$. Use the same dyadic induction as for the right interval, with windows ending at $T$ and lengths $D r^{A-pq}$. At radius $R\in[r,2r]$ write $X=KR^p$. The coarser estimates and Hardy's inequality yield [critical growth at every radius at least $R$](../FengWangKac/BoltzmannMassLeftGrowth.lean) with constant $C X^q R^{-\sigma}$. Substitution into the upper increment estimate from the terminal mean proof gives the [upper increment](../FengWangKac/BoltzmannMassLeftMotion.lean)

$$
 Y_t(R)-Y_\tau(R)\le C X^{2q} R^{2-A}(t-\tau).
$$

The cancellation at a maximum is essential here. A crossing of $XR^2$ therefore [persists backwards](../FengWangKac/BoltzmannMassLeftHold.lean) at half height for $dR^A/X^{2q-1}$. When $X\le1$ this fits the coarser window. On a scale with $P_i\le M$ the test would give $d 2^{-b_*}\le M X^{2q-1-b_*}$, excluding small $X$. At $X$ bounded below, use forward persistence from the radial estimate whenever the required interval fits before $T$. Otherwise [the terminal quadratic mass bound](../FengWangKac/BoltzmannMassLeftLarge.lean) applies directly.

**Finite ranges of scales.** On each exceptional scale the elementary bound costs a factor eight. For any prescribed $E>0$, choose $M$ sufficiently large given an upper bound on the subsequential means. The [iteration](../FengWangKac/BoltzmannMassLeftIterate.lean) gives $Y_T(R)\le K r^{-E}R^j$ for $r\le R\le1$ at arbitrarily small dyadic $r$, with $j=2+p>\kappa$. The same estimate holds at $s$ by the forward argument. At each such radius the [truncated pressure](../FengWangKac/BoltzmannMassLeftTrade.lean) is at most $C r^{-E}$, whereas the critical mass ratio is at most $K r^{j-\kappa-E}$. Choose $E(1+m)<j-\kappa$ in the [single-slice criterion](#unweighted-criteria-on-a-single-time-slice). This proves regularity of both endpoints. Restriction of the same interval test gives every intermediate time.

#### High density above the loss exponent

Suppose $\gamma+\nu<-2$, $A=-2-\gamma$ and $p>3/(3+\gamma)$. Fix $0<s<T$. Regularity throughout $[s,T]$ is [equivalent](../FengWangKac/BoltzmannMassScaleCriterion.lean) to the existence of a positive measurable $Z$ satisfying

$$
 L^p|\{v:u_t(v)>L\}|\le Z(t)^{p-3}
 \quad\text{for a.e. }t\in(s,T],\quad L\ge Z(t),
 \qquad
 \liminf_{n\to\infty}\frac1n\int_s^T\min(Z(t)^A,2^{nA})\,dt<\infty.
$$

A [finite weak time norm](../FengWangKac/BoltzmannMassScaleTruncation.lean) of exponent one for $Z^A$ suffices. In particular it suffices for the weak $L^p$ velocity norm to have a finite weak time bound of exponent $Ap/(p-3)$, which is less than one. This uses $Z(t)=\max(1,\|u_t\|_{p,\infty}^{p/(p-3)})$. The bound can be arbitrarily large. The equality $p=3/(3+\gamma)$ remains outside this argument.

For the proof, put $a=1-3/p>A$. On a slice where $RZ\le1$ split the exponential average at $L=(ZR)^a/R\ge Z$. The [excess bound](../FengWangKac/BoltzmannMassScaleSplit.lean) costs $2Z^{p-3}L^{1-p}=2(ZR)^a R^2$. The lower part costs a constant times $LR^3$. Hardy's inequality covers $RZ\ge1$. Thus the [normalized mass](../FengWangKac/BoltzmannMassScaleHigh.lean) satisfies $X\le C\min(1,(RZ)^a)$. The proof works directly with this bound on the exponential probes for any $a>A$. Choose $A/a<b_*<1$ with $b_*\ge A$. The [dyadic estimate](../FengWangKac/BoltzmannMassScaleBudget.lean) bounds the interval cost for $2^{-i-1}\le R\le2^{-i}$ by a constant times

$$
 \int_s^T\min(2^{iA},2^{i(A-ab_*)}Z(t)^{ab_*})\,dt .
$$

[Summation](../FengWangKac/BoltzmannMassScaleLog.lean) through $i=n-1$ gives the displayed truncation up to a constant. The preceding closed interval result now applies. A regular interval admits constant $Z$.

The [global statement](../FengWangKac/BoltzmannMassScaleGlobal.lean) allows an interval on either side of each positive time. If uniform entropic chaos fails, a single $t>0$ with pointwise entropic chaos on $[0,t]$ forces the normalized integrals to tend to infinity for **every** $p>3/(3+\gamma)$, every positive compact interval of nonzero length containing $t$ and every admissible $Z$. The estimates from the initial conditions have not yet ruled this out.

#### Logarithmic growth of truncated height integrals

[LogPeak.log_iff](../FengWangKac/BoltzmannLogPeakGlobal.lean) proves a further equivalent condition for all $\sigma>0$. For every $s>0$ there must be $T>s$, $K<\infty$ and a positive measurable $Z$ majorizing $\|u_t\|_\infty$ almost everywhere on $(s,T]$, such that
$$
 \int_s^T \min\{Z(t)^A,2^{nA}\}\,dt\le Kn\qquad(n=1,2,\ldots).
$$
Thus at a first loss $s$ the ratio of this integral to $n$ must be unbounded on every right interval and for every such majorant. For each $\sigma>0$ this [holds at every singular time](../FengWangKac/BoltzmannSuperlevelTemporal.lean). The weak bound implies the logarithmic estimate by [integration of the distribution function](../FengWangKac/BoltzmannOsgoodTail.lean).

For sufficiency choose $A<b_*<1$. At a time counted by the preceding interval test, Hardy and the height bound give $X\le C\min(1,RZ(t))$. For $2^{-i-1}\le R\le2^{-i}$ this implies
$$
 \frac{X^{b_*}}{R^A}\le C'\min\{2^{iA},2^{i(A-b_*)}Z(t)^{b_*}\}.
$$
Choose $P_i$ to be the [time integral of the right side](../FengWangKac/BoltzmannLogPeakBudget.lean). The [geometric sum](../FengWangKac/BoltzmannLogPeakGeometry.lean) of these profiles for $0\le i<n$ is bounded pointwise by $C''\min(Z(t)^A,2^{nA})$. The [integrated estimate](../FengWangKac/BoltzmannLogPeakIntegral.lean) gives the required bounded means. Neither the growth estimate nor a substitute sufficient for arbitrary data has been deduced here from the initial bounds.

#### One-sided integrals of density potentials

Let $A=-2-\gamma$, $\sigma=A-\nu>0$ and $P_\delta(t,x)=\int |v-x|^{-2-\delta}u_t(v)\,dv$. At each $s>0$ choose $T>s$, $0<\delta\le1$, $\alpha\ge0$ with $\delta+\nu\alpha>A$. The [test](../FengWangKac/BoltzmannRightCostPotential.lean) asks for a nonnegative integrable function $Z$ on $(s,T]$ and finite constants $K,B$ such that
$$
 P_\delta(t,x)\le K Z(t)\quad\text{for almost every }t\text{ and every }x,\qquad
 \int_s^{s+h}Z(t)\,dt\le Bh^\alpha\quad(0<h\le T-s).
$$
The test at every positive time is [equivalent to global classical continuation with the quantitative conclusions](../FengWangKac/BoltzmannRightCostGlobal.lean) and gives uniform entropic chaos. For every $\sigma>0$ it also [characterizes each regular time separately](../FengWangKac/BoltzmannSuperlevelTemporal.lean).

The [localized iteration](../FengWangKac/BoltzmannMassTimeStep.lean) only needs the interval bound above within a window of length at most $C R^\nu$. Over any subinterval of length $h$ on which $eJ_t(w,R)\ge X R^2$ for some possibly moving center $w$, the potential bound yields $hX\le C'R^{\delta+\nu\alpha}$. Choose $b_*<1$ sufficiently close to one that $b_*(\delta+\nu\alpha)>A$. Then $hX^{b_*}=h^{1-b_*}(hX)^{b_*}\le C''R^A$. This [improves the mass exponent](../FengWangKac/BoltzmannRightCostGrowth.lean) on the slice at $s$ itself.

For $0<\sigma<\nu$, choose $\delta$ slightly below $\nu$ and use the [weighted estimate](#weighted-inverse-powers-of-distance). A right integral bound on $2+D_*$ with $\alpha>\sigma/\nu$ [suffices for regularity](../FengWangKac/BoltzmannRightCostBill.lean). Hence at **every** singular $s$ in this range,
$$
 \limsup_{h\downarrow0}h^{-\alpha}\int_s^{s+h}D_*(t)\,dt=\infty
 \qquad(\alpha>\sigma/\nu).
$$
The [right-sided result](../FengWangKac/BoltzmannRightCostBurst.lean) is a limsup. There is also [two-sided divergence](../FengWangKac/BoltzmannRightCostEscape.lean) without a prescribed rate. For each $M$ there are $\varepsilon>0$ and $j_0$ such that $D_j(t)>M$ for **all** $j\ge j_0$ and $|t-s|<\varepsilon$. In particular $D_*(s)=\infty$ and $D_*(t)\to\infty$ as $t\to s$. Indeed, bounded dissipation along any sequence $j_i\to\infty$, $t_i\to s$ would give a uniform weighted inverse bound with $\delta=\sigma$. [Lipschitz continuity and Fatou's lemma](../FengWangKac/BoltzmannRightCostClosed.lean) pass it to $u_s$, contradicting the [singular slice criterion](../FengWangKac/BoltzmannSliceBoundCriterion.lean). An integrable function can have both kinds of divergence, so the time budget alone does not exclude such a singularity.

### One-sided weak integrability

The following argument works directly with the particle hierarchy. The criterion above removes its extra angular restriction in the strict supercritical case.

For $-3<\gamma<-2$ and $0<\nu<\min(1,2(\gamma+3))$, [WeakPeak.chaos](../FengWangKac/BoltzmannOsgoodPeak.lean) relaxes the time-integrability hypothesis. Write $A=-\gamma-2$. For every $s\ge0$ and $\varepsilon>0$ it suffices to have some $t>s$ and a positive measurable majorant $Z(r)\ge\|f_r\|_\infty$ for almost all $r\in(s,t]$ satisfying
$$
 \sup_{\lambda>0}\lambda\,|\{r\in(s,t]:Z(r)^A>\lambda\}|\le\varepsilon .
$$
In particular [RightDecay.chaos](../FengWangKac/BoltzmannOsgoodDecay.lean) applies if
$$
 \operatorname*{ess\,lim}_{r\downarrow s}(r-s)\|f_r\|_\infty^A=0
 \qquad\text{for every }s\ge0.
$$
This hypothesis tests only times strictly to the right of $s$. Neither condition is known here for all the data of the manuscript.

The proof discards relative speeds below $\rho_n=2\cdot4^{-n/(\gamma+3)}$. [The discarded contribution](../FengWangKac/BoltzmannOsgoodScales.lean) is bounded by a constant times $4^{-n}$. Set $B=4^{A/(\gamma+3)}$. The estimate on the remaining speeds follows by combining [the Fisher bound](../FengWangKac/BoltzmannOsgoodTruncated.lean) with the peak bound, giving a rate at most $C\min(Z^A,B^n)$. Summing [geometric layers](../FengWangKac/BoltzmannOsgoodTail.lean) bounds its integral by $C(t-s+nB\varepsilon)$. Choose $\varepsilon$ small and then $n$ large. The [comparison estimate](../FengWangKac/BoltzmannOsgoodInterval.lean) amplifies the error by at most $2^n$, so agreement at $s$ extends throughout this interval. A [one-sided bound on growth](../FengWangKac/BoltzmannOsgoodGrowth.lean) then [propagates agreement on the whole half-line](../FengWangKac/BoltzmannOsgoodRight.lean).

In the same angular range, [Renewal.chaos_off_control](../FengWangKac/BoltzmannRenewalSingular.lean) requires one-sided uniqueness only at **singular times where the weak peak test above fails**. If also $0<\sigma<\nu$, [Renewal.exceptional](../FengWangKac/BoltzmannRenewalExceptional.lean) puts every such obstruction in a compact null set of Hausdorff dimension at most $\sigma/\nu$. The small size of the set alone does not establish uniqueness.

## Almost invariant particle laws at selected times

Assume $\nu<1$. Write $X_i=(1+|v_i|^2)^{1/2}$ and $\delta=(3+\gamma)/2>0$. Under the initial hypotheses above, [Late.particles_average](../FengWangKac/BoltzmannFifthAverage.lean) gives a constant $C$ such that
$$
\frac1T\int_0^T \mathbb E_{F_N(s)} X_i^{2+\delta}\,ds \le C
\qquad (T\ge1,\ N\ge2).
$$
The proof tests the master equation against $N\sum_i X_i^5/\sum_i X_i^2$ with a compact cutoff in total energy. The reflected [two-body estimate](../FengWangKac/BoltzmannFifthPair.lean) yields a negative term of order $5+\gamma$. A [weighted Hardy estimate](../FengWangKac/BoltzmannFifthHardy.lean) and [summation over labels](../FengWangKac/BoltzmannFifthCollect.lean) bound the singular error by a constant times $N$. After [removing the cutoff](../FengWangKac/BoltzmannFifthLimit.lean), conservation of the joint momentum and energy law [controls all integer powers of the empirical energy](../FengWangKac/BoltzmannFifthPower.lean). This permits the [loss of $\delta$ in the exponent](../FengWangKac/BoltzmannFifthUnweight.lean) to remove the energy denominator.

Let $V_{ij}'$ be the configuration after scattering labels $i,j$ in direction $\omega$. Define
$$
J_{ij}(F)=\int_{\mathbb R^{3N}}\int_{\mathbb S^2}
  |F(V_{ij}')-F(V)|\,d\omega\,dV .
$$
[Late.selection](../FengWangKac/BoltzmannJumpGapTimes.lean) gives $M$ such that for each $\varepsilon>0$ there is a finite $T_\varepsilon\ge1$ with the following property. For every $T\ge T_\varepsilon$, $N\ge2$ and $i\ne j$, one can choose $0<s\le T$ such that
$$
\mathbb E_{F_N(s)}X_i^{2+\delta}\le M,\qquad J_{ij}(F_N(s))\le\varepsilon .
$$
The time $s$ may depend on $N$. The proof bounds the [time integral of the squared discrepancy](../FengWangKac/BoltzmannJumpGapBudget.lean) on a fixed collision window by the initial relative entropy per particle times a window-dependent constant. [Exchangeability and reversal](../FengWangKac/BoltzmannJumpGapCompare.lean), [angular positivity](../FengWangKac/BoltzmannJumpGapSmallAngles.lean), the second moment and the [small relative speed bound](../FengWangKac/BoltzmannHSLwlSeparation.lean) make the [omitted contribution](../FengWangKac/BoltzmannJumpGapUniform.lean) uniformly small.

## Joint limit at large times

For the whole range $\gamma+\nu\le-2$ under the stated data and angular assumptions, [Late.joint](../FengWangKac/BoltzmannLargeTimeResult.lean) applies to every viscosity limit $f_t$. Write $G$ for the Maxwellian with the initial momentum and energy and $H$ for the unnormalized relative entropy. For every $\varepsilon>0$ and fixed $k\ge1$, there are $N_0\ge k$ and $T_0\ge1$ such that for all $N\ge N_0$ and $t\ge T_0$,
$$
\frac{H(F_N(t)\mid G^{\otimes N})}{N}\le\varepsilon,\qquad
\frac{H(F_N(t)\mid f_t^{\otimes N})}{N}\le\varepsilon,\qquad
\|F_N^{(k)}(t)-f_t^{\otimes k}\|_1\le\varepsilon .
$$
[Late.from_datum](../FengWangKac/BoltzmannLargeTimeLimits.lean) supplies the solution and particle system from the initial hypotheses. The two thresholds work independently, so the limits hold along any path $N,t\to\infty$. For fixed $t$ after a possible singularity, convergence as $N\to\infty$ remains open in general.

To see why a single selected time suffices, reveal labels one at a time. Each [entropy increment](../FengWangKac/BoltzmannPredictIncrement.lean) is an average one-site relative entropy. The conditional single-site law inherits a [mean Fisher bound](../FengWangKac/BoltzmannPredictFisher.lean). The [one-site estimate](../FengWangKac/BoltzmannHSLxdEntropy.lean) controls its entropy by the moment and Fisher costs with an arbitrarily small prefactor, plus a constant times its collision discrepancy and the errors in momentum and energy.

The conditional two-site law need not be a product. [Pinsker's inequality and reversal](../FengWangKac/BoltzmannPredictProfile.lean) control the discrepancy introduced by replacing it with the product of its marginals. The information cost of this replacement [telescopes](../FengWangKac/BoltzmannPredictTelescope.lean). Conservation of total momentum and energy, exchangeability and truncation [control the fluctuations](../FengWangKac/BoltzmannHSLxgDeviation.lean) as long as at least $m$ labels remain. For the last $m$ increments a [uniform bound](../FengWangKac/BoltzmannPredictSafe.lean) suffices.

With $m$ fixed by the tolerance, the [static estimate](../FengWangKac/BoltzmannPredictStatic.lean) bounds the entropy at the selected time by $N\varepsilon+(B+m)D$, where $B,D$ are independent of $N$ and of the selected time. [Monotonicity relative to equilibrium](../FengWangKac/BoltzmannLargeTimeCriterion.lean) carries this estimate forward. The [transfer to the evolving reference](../FengWangKac/BoltzmannLargeTimeCompare.lean) uses relaxation of the viscosity limit, its uniform Gaussian lower bound and the marginal Pinsker estimate.

## A sufficient square bound and its limitation at time zero

For $P_t(v,w)=f_t(v)f_t(w)$ put
$$
 X_t(v,w)=\int W\left(\frac{P_t(v',w')}{P_t(v,w)}-1\right)d\sigma,\qquad
 H_t(v,w)=X_t(v,w)-\frac{Q_t(v)}{f_t(v)}-\frac{Q_t(w)}{f_t(w)}
$$
with $Q_t=Q(f_t,f_t)$. [Fluctuation.chaos](../FengWangKac/BoltzmannHSUxChaos.lean) proves uniform entropic chaos for a viscosity limit if, on every $(0,T]$, $\|H_t\|_{L^2(P_t)}$ has an integrable upper bound. The argument tests the product law against a [backward particle observable](../FengWangKac/BoltzmannHSUxMaster.lean). The resulting centered pair sum has [vanishing integrated tail errors](../FengWangKac/BoltzmannHSUxBudget.lean) after truncation and passage to large $N$. This yields [contiguity](../FengWangKac/BoltzmannHSUxContiguity.lean) at any fixed $T>0$. Any sequence of events whose product probabilities go to zero at $T$ also has vanishing particle probabilities there.

The [Schwartz packet datum](../FengWangKac/BoltzmannPacketExample.lean) rules out this hypothesis in general. For $0<\nu<1$, write $R=1000^j$ and $s=e^{-2R^2}R^\gamma$. On the outgoing tube, [the product probability](../FengWangKac/BoltzmannPacketProduct.lean) is at most $C^2(ts)^2/R^6$ and [the gain from large deflections](../FengWangKac/BoltzmannPacketCloseGain.lean) is at least $cs$. The [remaining signed angular contribution](../FengWangKac/BoltzmannSquareTubeAngle.lean) costs at most $O(R^2)$ times the product probability. Both [one-particle subtractions](../FengWangKac/BoltzmannSquareTubeProject.lean) together cost at most $O(ts)$ by the uniform $L^1$ bound on the collision flux. Testing $H_t$ on this tube therefore gives, for large $j$,
$$
 \|H_t\|_{L^2(P_t)}\ge c'R^3/t
 \qquad (e^{-20R^2}\le t\le e^{-12R^2}).
$$
[Integration](../FengWangKac/BoltzmannSquareTubeIntegral.lean) costs at least $8c'R^5$ even on this one window. Consequently [no envelope exists](../FengWangKac/BoltzmannSquareTubeFailure.lean) on any interval starting at zero for any positive representative of the viscosity limit. At $\gamma=-2$, [PacketsTest.endpoint](../FengWangKac/BoltzmannSquareTubeSeparation.lean) gives a global classical solution with uniform entropic chaos for the same datum and every angular power order below one, despite this failure. This example leaves open the use of square bounds on intervals separated from time zero.

## Restarting the comparison at a positive time

[Restart.chaos](../FengWangKac/BoltzmannRestartChaos.lean) gives another sufficient condition for uniform entropic chaos of the viscosity limit. It uses the positive tail of an independent-sample statistic on each $0<s<T$. No estimate uniform as $s\downarrow0$ is required. Write

$$
 L_N=\lceil(1+\log N)^4\rceil,\qquad
 S_N(H_t)=\frac{1}{N-1}\sum_{i<j}H_t(V_i,V_j),\qquad V_i\ \text{i.i.d. with law } f_t.
$$

The [hypothesis](../FengWangKac/BoltzmannRestartTransfer.lean) asks for a nonnegative $J\in L^1(s,T)$ such that for each positive integer $k$ the expected excesses above $kL_N J(t)$ are integrable in time for all sufficiently large $N$, and

$$
 2^{3kL_N}\int_s^T\mathbb E_{f_t^{\otimes N}}
   (S_N(H_t)-2kL_NJ(t))_+\,dt\longrightarrow0 .
$$

Lean uses elapsed time $t-s$ as the argument of $J$. The theorem also allows one admissible start in the short classical interval for almost every terminal time.

For a terminal observable between zero and one, evolve it backwards by the cutoff particle semigroup and denote its expectation under $f_t^{\otimes N}$ by $q_N(t)$. The [one-sided derivative bound](../FengWangKac/BoltzmannRestartExcess.lean) bounds $-q'_N$ by $rJq_N$, the expected positive excess at $rJ$ and the cutoff error. The [cutoff selection](../FengWangKac/BoltzmannRestartChoice.lean) makes the integrated error negligible at every fixed exponential multiple of $L_N$ while retaining convergence of the dual pairing. On subintervals with $\int J\le1/2$, [iteration at level](../FengWangKac/BoltzmannRestartScale.lean) $r=2kL_N$ transfers the decay $2^{3kL_N}q_N(t)\to0$ at the right endpoint to $2^{kL_N}q_N(s)\to0$ at the left. A finite subdivision therefore preserves decay at every fixed multiple of $L_N$.

At the restart time, the [short-time estimate](../FengWangKac/BoltzmannRestartLog.lean) gives a total entropy bound $D_N(s)\le C L_N$. For $0\le B\le1$ and $\lambda=k L_N\log 2$, the [entropy inequality](../FengWangKac/BoltzmannRestartEntropy.lean) gives

$$
 \mathbb E_{F_N(s)}B\le\frac{C}{k\log 2}+2^{kL_N}\mathbb E_{f_s^{\otimes N}} B.
$$

First send $N$ to infinity and then $k$ to infinity. [Concentration of bounded empirical tests](../FengWangKac/BoltzmannRestartDeviation.lean) supplies the terminal estimate since $L_N=o(N)$. The [empirical criterion](../FengWangKac/BoltzmannHSLtTests.lean) then gives the uniform conclusion. Verification of the positive-time tail hypothesis for arbitrary supercritical data remains open.

### A reduction to two velocities

[Restart.pair_chaos](../FengWangKac/BoltzmannRestartPairChaos.lean) is sufficient under the following hypothesis on each $0<s<T$. Choose a positive integrable $Z$ with $\|H_t\|_{L^2(P_t)}\le Z(t)$ almost everywhere on this window and put $h_t=H_t/Z(t)$. Suppose nonnegative integrable functions $e_N$ satisfy

$$
 Z(t)\int (h_t^2-\sqrt N)_+\,dP_t\le e_N(t),\qquad
 2^{k L_N}\int_s^T e_N(t)\,dt\longrightarrow0
$$

for every fixed positive integer $k$. Only independent pairs enter these tests.

The [finite-sample estimate](../FengWangKac/BoltzmannSampleBound.lean) for a symmetric centered kernel $h$ with $\int h^2\,d(\mu\otimes\mu)\le1$ gives, for $N\ge2$ and $r\ge0$,

$$
 \mathbb E_{\mu^{\otimes N}} (|S_N(h)|-512r)_+
 \le C e^{-r}+C N^{3/2}e^{-c\sqrt N}
       +16N^2\int(h^2-\sqrt N)_+\,d(\mu\otimes\mu).
$$

Here $c,C>0$ are universal. The [exchange identity](../FengWangKac/BoltzmannSamplePool.lean) writes the squared coefficient bound for the symmetrized statistic as eight times the exchange average of $\sum_{i<j} h(V_i,V_j)^2$. The [conditional sign estimate](../FengWangKac/BoltzmannSampleSwaps.lean) handles small squared sums. The large sums are controlled by [centering the clipped square](../FengWangKac/BoltzmannSampleClip.lean), bounding its [one-site projection](../FengWangKac/BoltzmannSampleProjection.lean), and [integrating the remainder](../FengWangKac/BoltzmannSampleRemainder.lean) under the two-site law.

Taking $r=4kL_N$ gives the preceding criterion with $J=1024Z$. The single-pair condition can be stringent near $v=w$ for very soft potentials. No such tail bound for arbitrary viscosity limits is asserted.

## Retaining dissipation near equal velocities

For a backward cutoff observable $0\le B\le1$, [Dissipative.chaos](../FengWangKac/BoltzmannDissipativeChaos.lean) uses $q(t)=\int f_t^{\otimes N} B(t)^2$ in the positive-time argument. Set $P=f_t(v)f_t(w)$ and $P'=f_t(v')f_t(w')$. A [charge](../FengWangKac/BoltzmannDissipativeCharge.lean) $d$ is a measurable function of the collision with $|d|\le |P'-P|$ and

$$
 2\{P x(y-x)+P'y(x-y)\}\le d\,x^2+d'\,y^2
 \qquad(x,y\in\mathbb R),
$$

where the prime on $d$ denotes collision reversal. For any measurable reversal-invariant set of events one can take

$$
 d=\frac{(P'-P)^2}{2(P'+P)}
$$

on that set and $d=P'-P$ elsewhere. In particular [the set can be defined by a bound on relative speed](../FengWangKac/BoltzmannDissipativeKernel.lean). The [generator estimate](../FengWangKac/BoltzmannDissipativeMaster.lean) follows by pairing the two orientations. The [derivative estimate](../FengWangKac/BoltzmannDissipativeDerivative.lean) now involves

$$
 A(v,w)=\frac{\int W d\,d\sigma}{P}
 -\frac{Q(f_t,f_t)(v)}{f_t(v)}-\frac{Q(f_t,f_t)(w)}{f_t(w)} .
$$

The [time-window hypothesis](../FengWangKac/BoltzmannDissipativeAdvance.lean) uses the same decay as the restart criterion, with $(S_N(A)-rJ(t))_+$ in place of the original excess. More precisely, for each fixed $k>0$, all sufficiently large $N$, $r=kL_N$, and almost every time, one may choose a charge with expected excess at most $E_{r,N}(t)$. The majorants must be nonnegative and integrable and satisfy $2^{3kL_N}\int_s^T E_{2kL_N,N}(t)\,dt\to0$. The [proof](../FengWangKac/BoltzmannDissipativeChain.lean) does not require a measurable selection of charges. At the restart time Cauchy–Schwarz transfers the bound from the square to the observable.

### Separating the single-particle correction

[Screen.chaos](../FengWangKac/BoltzmannScreenChaos.lean) reduces this condition to a [decomposition](../FengWangKac/BoltzmannScreenWindow.lean) under $\mu(dv)=f_t(v)\,dv$. On each positive time interval take a nonnegative integrable $Z(t)$. For all sufficiently large $N$ and almost every time, suppose that a charge and functions $K,h$ satisfy

$$
 A(v,w)\le Z(t)(K(v,w)+h(v)+h(w)),\qquad
 \int K^2\,d\mu^{\otimes2}\le1,\qquad
 \int e^h\,d\mu\le e^{2/N}.
$$

Here $K$ is symmetric and centered. Require also the same integrable majorants and rapid decay as in the two-velocity criterion for $Z(t)\int(K^2-\sqrt N)_+\,d\mu^{\otimes2}$. The [one-site condition](../FengWangKac/BoltzmannScreenProjection.lean) follows from $|h|\le1$, $\int h\,d\mu\le1/N$ and $\int h^2\,d\mu\le1/N$. In particular, the bias need not vanish. The [finite-sample bound](../FengWangKac/BoltzmannScreenStatistic.lean) uses the identity
$\sum_{i<j}(h_i+h_j)=(N-1)\sum_i h_i$ and yields the time-window hypothesis with $J=1026 Z$.

These are sufficient conditions. Establishing them for every viscosity limit beyond the critical line remains open.

### Removing a local power singularity from the tail test

[LocalPart.chaos](../FengWangKac/BoltzmannLocalPartChaos.lean) needs the square and tail estimates only for the part of the kernel supported on $|v-w|>r$, for some fixed $0<r<1$ on each positive time interval. Here and below the restriction is on relative speed. The following local assumptions replace the two estimates at smaller speeds.

Choose $1\le\alpha<3/2$. At almost every time write $g=f_t$, $z=v-w$, $P=g(v)g(w)$, $W=|z|^\gamma b$, and suppose
$$
 g\le M,\qquad
 \left|\int W(P'/P-1)\,d\sigma\right|\le K|z|^{-\alpha},
 \qquad
 \frac1P\int W\,\frac{(P'-P)^2}{2(P'+P)}\,d\sigma\le L
 \quad(0<|z|\le r).
$$
Take $B=1+4\pi M/3$, $I_\alpha=\int_{|x|<1}|x|^{-2\alpha}\,dx$. These constants may depend on time. The [local bounds](../FengWangKac/BoltzmannLocalPartPower.lean) require the same positive integrable scale $R$ as in the estimate away from the diagonal, with
$$
 R\ge4K,\qquad R\ge4BL,\qquad R^2\ge16BM I_\alpha K^2.
$$

For $\nu<1$, an explicit way to obtain the two angular bounds uses $\alpha=-\gamma/2$. Assume $g$ is positive with differentiable logarithm and
$\|\nabla\log g(v)-\nabla\log g(w)\|\le H|v-w|^{\alpha-1}$ at distances at most $2r$. The [collision chord estimate](../FengWangKac/BoltzmannLocalPartScore.lean) bounds $|\log(P'/P)|$ by $2^{\alpha-1}H|z|^\alpha\theta$. Put $D=2^{\alpha-1}H\exp(\pi 2^{\alpha-1}Hr^\alpha)$ and $B_j=\int b\theta^j\,d\sigma$. The [linear term](../FengWangKac/BoltzmannLocalPartRatio.lean) has $K=DB_1$, while [the quadratic term](../FengWangKac/BoltzmannLocalPartQuadratic.lean) has $L=D^2B_2$ since $\gamma+2\alpha=0$.

To see the role of the exponent, take $\delta=N^{-1/3}$. On $|z|\le\delta$ use the quadratic charge and dominate its angular integral divided by $P$ by $L$. On $\delta<|z|\le r$ keep the original kernel. [Cancellation on each speed band](../FengWangKac/BoltzmannLocalPartSpeed.lean) and the [ball probability estimate](../FengWangKac/BoltzmannLocalPartScale.lean) give a normalized mean between zero and $1/N$. The [change in the row mean](../FengWangKac/BoltzmannLocalPartYoung.lean) is bounded by $1/\sqrt N$. The square of the centered local part after division by $R$ is bounded by $N^{2\alpha/3}$.

The [finite-sample bound](../FengWangKac/BoltzmannGrowingBound.lean) permits a squared kernel bound $B_N=N^{1-a}$ with any fixed $a>0$. Its additional error is at most $C N B_N\exp(-cN/B_N)$, [small on the logarithmic scale](../FengWangKac/BoltzmannGrowingDecay.lean). Here $a=1-2\alpha/3>0$. [Separation.chaos](../FengWangKac/BoltzmannSeparationChaos.lean) combines this contribution with the independent-pair tail bound at speeds greater than $r$. The required time integrability and the estimates away from the diagonal remain hypotheses.
