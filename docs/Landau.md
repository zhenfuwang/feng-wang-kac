# Construction of the Landau reference flow

The [original estimates](../FengWangKac/OriginalPaper.lean) use a classical solution of the spatially homogeneous Landau equation. This guide follows the separate argument for constructing that input. The steps below use a symmetric explicit approximation in velocity space.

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
