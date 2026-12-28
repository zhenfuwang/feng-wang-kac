# Construction of the Landau reference flow

The [original estimates](../FengWangKac/OriginalPaper.lean) use a classical solution of the spatially homogeneous Landau equation. This guide follows the separate argument for constructing that input. The steps below use a symmetric explicit approximation in velocity space.

[Admissible](../FengWangKac/LandauAdmissible.lean) allows local Lipschitz control of the initial density gradient with the prescribed weights, together with upper bounds on entropy and Fisher information. The original hypotheses imply these conditions. For [weak initial logarithmic derivatives](SharpLocal.md), [admissible_of_control](../FengWangKac/LandauControlBounds.lean) obtains the two information bounds from the density and score envelopes. [Admissible.exists_complete](../FengWangKac/LandauGlobalSolution.lean) applies in both cases.

## Finite intervals

A [piece](../FengWangKac/LandauPiece.lean) on $[0,T]$ is continuous and nonnegative, solves the Coulomb equation classically in the interior, and has upper bounds $K\langle v\rangle^{-8}$ on the density and $K\langle v\rangle^{-4}$ on each second spatial derivative. The constant can depend on the interval. A [weighted comparison](../FengWangKac/LandauPieceUnique.lean) proves uniqueness through both endpoints. Thus pieces from the same initial density agree on overlaps. [Gluing](../FengWangKac/LandauPieceGluing.lean) requires one such piece for each finite horizon. [Complete.mass_fisher](../FengWangKac/LandauPieceTrajectory.lean) recovers the unit mass and local Fisher bounds used in the original estimates.

## Regularized diffusion through first passage

[Walk.existence](../FengWangKac/LandauWalkSolution.lean) starts with a smooth nonnegative profile supported in a closed ball and strictly below $B$. Choose a probability law $\rho$ supported there, three smooth velocity fields $W_i(w,x)$ that vanish outside the ball in $x$, and a smooth source $0\le q\le 8\pi$ supported there. The constructed solution satisfies

$$
\partial_t u(t,x)=\frac16\sum_{i=1}^3\int u(t,w)\,D^2u(t,x)[W_i(w,x),W_i(w,x)]\,d\rho(w)+q(x)u(t,x)^2 .
$$

The solution stays nonnegative, has the same support bound, and has jointly continuous spatial derivatives of every order through the endpoints. Its lifetime $\tau$ is positive. Either $\tau=T$ or $u(\tau,x)=B$ for some $x$ inside the closed ball. Time derivatives at the endpoints are taken within the interval.

1. The [step](../FengWangKac/LandauWalkStep.lean) averages the two evaluations at $x\pm\sqrt{\delta u(w)} W_i(w,x)$, averages over $i,w$, then adds $\delta q(x)u(x)^2$. Only continuity of the amplitude in $w$ is needed for [spatial differentiation](../FengWangKac/LandauWalkMean.lean).
2. The [pullback formula](../FengWangKac/LandauWalkPullback.lean) writes the full spatial jet after composition as $(I+rA(r,w,x))$ applied to the jet at the displaced point. The [parallelogram identity](../FengWangKac/LandauWalkBalance.lean) controls the difference between the jets at the two endpoints. The positive and negative steps together cost a [factor of at most $1+Cr^2$](../FengWangKac/LandauWalkStability.lean).
3. The reaction is [linear in the highest jet](../FengWangKac/LandauWalkReaction.lean) once lower orders are bounded. Induction gives [bounds independent of the time grid](../FengWangKac/LandauWalkUniform.lean) at every fixed spatial order. These constants may depend on the fields and the initial derivatives.
4. The [generator error](../FengWangKac/LandauWalkConsistency.lean) is $O(\sqrt{\delta})$. The [space and time moduli](../FengWangKac/LandauWalkModulus.lean) give a subsequence converging along with the stopping times. [Local derivative bounds](../FengWangKac/LandauWalkSpatialLimit.lean) upgrade pointwise convergence to convergence of every spatial derivative. [The integral equation](../FengWangKac/LandauWalkEquation.lean) holds through the limiting stopping time.

The fixed-field theorem leaves three issues for the Coulomb equation. They are uniform estimates as the regularization and velocity cutoff are removed, passage from the initial regularity in Assumption 1.2, and exclusion of early stopping at a sufficiently high density level.

## Coulomb cutoffs and uniform propagation

Write $w_m(x)=\langle x\rangle^{-2m}$. For $\varepsilon>0$ the [kernel](../FengWangKac/LandauCutKernel.lean) has bilinear form
$$
a_\varepsilon(z)[p,q]=\frac{(z\times p)\cdot(z\times q)}{(\varepsilon^2+|z|^2)^{3/2}}.
$$
With $\chi_R=1$ on the ball of radius $R$ and zero outside the ball of radius $2R$, [Cut.solve](../FengWangKac/LandauCutFlow.lean) constructs a stopped solution of
$$
\partial_t u=\chi_R^2\big((a_\varepsilon*u):D^2u+8\pi u^2\big).
$$
This approximating equation retains the exact scalar reaction from the target equation. The argument does not require conservation of the mass of the approximations.

[Cut.propagation](../FengWangKac/LandauCutPropagation.lean) is uniform for $0<\varepsilon\le1$ and all sufficiently large $R$. Assume that the initial profile satisfies $u(0,x)\ge d e^{-A|x|^2}$ on $|x|\le R$ and $|\partial^I u(0,x)|\le H w_m(x)$ globally through order $n$, with $m\ge3$. All these upper bounds propagate up to and including the stopping time with a new constant depending only on $n,m,H,d,A,B,T$. In particular the order-two estimate needs no initial control of derivatives of order three or higher.

1. [Polynomial decay](../FengWangKac/LandauCutDecay.lean) bounds the trace of the diffusion. The [Gaussian comparison](../FengWangKac/LandauCutLower.lean) loses at most $d e^{-A R^2}$ in the lower bound. This gives [ellipticity](../FengWangKac/LandauCutEllipticity.lean) of the convolution before multiplication by $\chi_R^2$, with a lower bound $c\langle x\rangle^{-3}$.
2. A [first derivative](../FengWangKac/LandauCutMatrixFirst.lean) of the diffusion matrix costs at most $C\chi_R\langle x\rangle^{-2}$. For [higher derivatives](../FengWangKac/LandauCutSecond.lean) one derivative stays on the kernel and the others move to the density. An [interior version](../FengWangKac/LandauCutInterior.lean) only needs density bounds of order zero outside a larger ball.
3. Write $Y_n=\sum_{|I|=n}|\partial^I u|^2$ using ordered words and $E_n=\sum_{|I|=n}(a_\varepsilon*u)[\nabla\partial^I u,\nabla\partial^I u]$. The [jet equation](../FengWangKac/LandauCutEvolution.lean) holds through both time endpoints. The [energy identity](../FengWangKac/LandauCutEnergyIdentity.lean) gives a term $-2\chi_R^2 E_n$. The [commutator bound](../FengWangKac/LandauCutJetPairs.lean) and [absorption](../FengWangKac/LandauCutJetYoung.lean) leave
$$
\partial_tY_n\le\chi_R^2(a_\varepsilon*u):D^2Y_n+K(Y_n+w_m^2)-\chi_R^2 E_n.
$$
4. For $n>0$, the constant in this [inequality](../FengWangKac/LandauCutCoefficients.lean) uses lower spatial orders. [Comparison](../FengWangKac/LandauCutGrowthWindow.lean) against a multiple of $w_{2m}$ closes the induction.

These estimates apply to the regularized solutions. To construct a piece one still needs positive-time smoothing, a limit starting from the stated initial regularity and a bound excluding early stopping for large $B$.

## Positive-time smoothing and the limiting equation

[Cut.smoothing](../FengWangKac/LandauCutSmoothing.lean) starts with weighted bounds on the density and its first derivatives. For $\delta>0$, $m\ge3$ and $n\ge0$, an initial weight $w_{m+n}$ suffices for bounds through order $n+1$ with weight $w_m$ on $[\delta,\tau]\times\{|x|\le r\}$. They hold when $r\ge1$ and $R\ge8^n r$ above a fixed cutoff threshold. The constants are independent of $r$, $R$ and $\varepsilon$.

The [two-order quantity](../FengWangKac/LandauCutBlend.lean) starting at $s$ is
$$
(t-s)\chi_r^2 w_2 Y_{j+1} + D\chi_r Y_j .
$$
At $t=s$ it uses only the lower order. The [localized energy inequality](../FengWangKac/LandauCutLocalEnergy.lean) controls derivatives of the two spatial factors. The [balance](../FengWangKac/LandauCutBlendGrowth.lean) uses $E_j\ge c w_2 Y_{j+1}$ to cover the extra term from the time derivative. [Iteration](../FengWangKac/LandauCutGainStep.lean) costs one weight index at each step.

For the original data, [averaging](../FengWangKac/LandauCutInitialAverage.lean) at radius $1/(n+1)$ and cutting off at radius $n+1$ keep all polynomial bounds through order two uniform. The proof uses local Lipschitz estimates on the gradient. It never evaluates the Hessian of the unsmoothed datum. The [approximations](../FengWangKac/LandauCutPrepared.lean) start strictly below any chosen $B>L_0$.

* [Compactness](../FengWangKac/LandauCutCompact.lean) uses joint Lipschitz estimates after freezing each flow at its stopping time. The limit agrees with the initial density at zero. [Attainment](../FengWangKac/LandauCutExit.lean) holds if the limiting time is less than $T$, since the polynomial bound keeps all threshold points in a fixed ball. In particular $\tau>0$.
* All [spatial derivatives](../FengWangKac/LandauCutLimitSpatial.lean) are jointly continuous for positive times through $\tau$. [Gaussian positivity](../FengWangKac/LandauCutLimitFloor.lean) holds on the whole closed interval.
* The [singular integral limit](../FengWangKac/LandauCutForceLimit.lean) uses an integrable majorant independent of the approximation. [Extraction.equation](../FengWangKac/LandauCutEquation.lean) establishes $\partial_t u=(a*u):D^2 u+8\pi u^2$ on $0<t<\tau$ and the associated time integral identity on $0\le t\le\tau$.

## Classical solutions up to the threshold

[Landau.stopped](../FengWangKac/LandauCutPiece.lean) constructs a classical piece for every initial density of the paper, every $B>L_0$ and every $T>0$. Its lifetime $\tau$ satisfies $0<\tau\le T$. If $\tau<T$, the density attains $B$ at a finite velocity at time $\tau$. The [smoothness argument](../FengWangKac/LandauBootstrapSmooth.lean) differentiates the singular convolution and the equation in successive orders. It supplies joint smoothness in the open time interval.

For $0<S<\tau$, [Stage.restrict](../FengWangKac/LandauStageTrajectory.lean) leaves time unchanged on a neighbourhood of $[0,S]$ and uses a smooth clock beyond it. This lets us differentiate on an open set. The equation for the new path is asserted only through $S$.

* A [widening Gaussian](../FengWangKac/LandauStageUpper.lean) controls the density on $[0,\tau)$ using the diffusion bound from polynomial decay. The [compact tests](../FengWangKac/LandauStageTest.lean) then yield [mass conservation](../FengWangKac/LandauStageMass.lean). Combining the Gaussian bounds gives [normalized profiles](../FengWangKac/LandauStageProfile.lean).
* Near each velocity $x$, the [mollified initial energy](../FengWangKac/LandauStageStart.lean) satisfies $Y_2(0,y)\le A\langle x\rangle^4 f_0(x)^2$ for all sufficiently fine approximations. The constant $A$ is independent of $x$. A [quadratic comparison](../FengWangKac/LandauStageContact.lean) adds $M_x|y-x|^2+C_x t$ to this bound. [Passing to the limit](../FengWangKac/LandauStageTransfer.lean) and covering each compact velocity ball proves [HessianRatioTrace](../FengWangKac/LandauStageTrace.lean). This step uses no continuity of the initial Hessian.
* The [first-order Bernstein argument](../FengWangKac/LandauStageGradient.lean) bounds the score by $G\langle v\rangle$. The [second-order identity](../FengWangKac/LandauStageHessian.lean) and [coupled comparison](../FengWangKac/LandauStageCoupled.lean) propagate the Hessian ratio. [Run.bounds](../FengWangKac/LandauStageFlux.lean) provides both logarithmic derivative bounds on $(0,S]$. The [initial difference quotient](../FengWangKac/LandauControlTrace.lean) yields joint continuity of the score up to zero. This is enough for [Fisher continuity](../FengWangKac/LandauStageFisherContinuity.lean) on $[0,S]$. The classical datum also supplies the Hessian bound at zero.

These constants may depend on $B$. Exclusion of early stopping requires an upper bound on the density independent of the chosen threshold.

## From the stopping time to the full half-line

[Stage.no_early_stop](../FengWangKac/LandauStageHorizon.lean) proves that for every $T>0$ and fixed datum there exists $B>L_0$ such that every extracted path reaches $T$. The key is to choose all the constants in the following argument before choosing $B$.

1. The [divergence identity](../FengWangKac/LandauStageDivergence.lean) gives the physical mass flux. A [dominated first variation](../FengWangKac/LandauStageFisherVariation.lean) and the symmetric two-particle identity prove [Fisher monotonicity](../FengWangKac/LandauStageFisher.lean) on $[0,S]$. The local logarithmic estimates justify differentiation. Their constants disappear from $I(u_t)\le I(f_0)$.
2. [Momentum and energy](../FengWangKac/LandauStageInvariants.lean) are conserved and [relative entropy](../FengWangKac/LandauStageEntropy.lean) is nonincreasing. The [inverse-square bound](../FengWangKac/LandauStageHardy.lean) controls the diffusion and its first derivative. Entropy and energy give [ellipticity](../FengWangKac/LandauStageCoefficients.lean).
3. [Testing truncated powers](../FengWangKac/LandauStageMomentGrowth.lean) bounds the growth of each moment by a multiple of the preceding one. [Induction](../FengWangKac/LandauStageMomentBound.lean) gives a bound through time $T$ for every order, in particular fourteen.
4. The [cylinder estimate](../FengWangKac/LandauStageCylinder.lean) gives $|\nabla u_t(v)|\le G B^{3/2}\langle v\rangle^3$ for $B\ge1$. Together with the moment and inverse-square bounds, [Stage.half_ceiling](../FengWangKac/LandauStageCeiling.lean) yields $B\le A$ whenever $u_t(x)\ge B/2$ for some $x$ and $0\le t\le S<\tau$. Choose $B>\max(1,L_0,A)$. Continuity gives $u_\tau(x)\le B/2$ for every $x$, contradicting attainment if $\tau<T$.

[Landau.global_solution](../FengWangKac/LandauGlobalSolution.lean) glues the pieces. On each $[0,T]$ the complete path [agrees with an extracted solution](../FengWangKac/LandauCompleteRun.lean) reaching $T+1$. This transfers all three conservation laws and [both dissipation identities](../FengWangKac/LandauCompleteInformation.lean) to the entire flow, with monotonicity from time zero. [Landau.reference](../FengWangKac/LandauReference.lean) proves that the resulting trajectory has unit mass and locally bounded Fisher information and is unique among such classical solutions with the same initial data. [original_from_initial](../FengWangKac/OriginalFromInitial.lean) uses this construction to solve both Cauchy problems and prove the original estimates.
