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
