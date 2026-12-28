# Continuous particle paths in Section 1.2

[Theorem `dynamics_from_initial`](../FengWangKac/KacProcessFromInitial.lean) starts from Assumption 1.2 and $N>0$.
It constructs a probability space and a Markov process $X$ with independent initial velocities of density $f_0$.
Its law at every $t\ge0$ is the unique weak solution of the Landau master equation from the product law.
[Theorem `dynamics_for_solution`](../FengWangKac/KacProcessProductLaw.lean) also accepts any such solution already in use in a convergence estimate.

There is one event of probability one on which $X$ is continuous and both
$\sum_i X_t^i$ and $\sum_i |X_t^i|^2$ are constant on $[0,\infty)$.
For every compact smooth test $\varphi$, $0\le s\le t$ and bounded measurable function $H$ of the past up to $s$, the [balance](../FengWangKac/KacProcessProductLaw.lean) is

$$
\mathbb E[H(\varphi(X_t)-\varphi(X_s))]
=\int_s^t \mathbb E[H L_N\varphi(X_r)]\,dr.
$$

Both the divergence operator and the diffusion generator with the original antisymmetric pair coefficients satisfy this identity.
The identity here integrates expectations in time. The proof does not assume the existence of a stochastic integral.
The [stochastic integral construction](StochasticIntegrals.md) continues from this identity.

## A Markov family on dominated measures

1. A [packet](../FengWangKac/KacProcessPacket.lean) is a nonnegative density bounded by one fixed integrable radial density. Its total mass can be zero. This is the class needed after restriction to past events.
2. [Existence](../FengWangKac/KacProcessExistence.lean) uses normalization, the centered radial construction and a separate zero-mass case. [Uniqueness](../FengWangKac/KacProcessUnique.lean) holds for the resulting [unnormalized curves](../FengWangKac/KacProcessCurve.lean).
3. [Transport](../FengWangKac/KacProcessTransport.lean) acts on measures by taking a density, evolving it and returning to measures. The [semigroup laws](../FengWangKac/KacProcessSemigroup.lean) follow by addition and time shift. This construction requires no transition density from a single point.

## From observations to paths

A [record](../FengWangKac/KacProcessRecord.lean) describes restrictions at a finite set of observation times and a final period of free evolution.
The [finite tables](../FengWangKac/KacProcessTable.lean) give consistent masses for patterns of yes and no answers.
They define a [measure on the answer space](../FengWangKac/KacProcessAnswerMeasure.lean).
A [countable code](../FengWangKac/KacProcessRead.lean) recovers each configuration measurably.
[Agreement of histories](../FengWangKac/KacProcessSample.lean) gives the required [finite-dimensional laws](../FengWangKac/KacProcessRealization.lean).

The [Markov property](../FengWangKac/KacProcessMarkov.lean) extends the record identity to every event of the natural past. Restricted one-time laws remain dominated by the same radial measure.
This gives the [event identity](../FengWangKac/KacProcessEvent.lean) and the [bounded multiplier identity](../FengWangKac/KacProcessMartingale.lean).
Absolute continuity at each time justifies changing from the divergence operator to the [diffusion generator](../FengWangKac/KacProcessDiffusion.lean).

## Continuity at the Coulomb singularity

Write $Y_t=\varphi(X_t)$ and $L=L_N$.
The [product rule](../FengWangKac/KacProcessProduct.lean) gives a useful cancellation in the [fourth moment balance](../FengWangKac/KacProcessCentered.lean).
At the intermediate time $r$, its rate is

$$
(Y_r-Y_s)^2 \big(6L(\varphi^2)(X_r)-(8Y_r+4Y_s)L\varphi(X_r)\big).
$$

The singularity of the drift prevents a direct uniform bound on the factor in parentheses.
[Splitting the generator](../FengWangKac/KacProcessGeneratorSplit.lean) bounds its absolute value by $C\delta^{-3}+\delta g$ for $0<\delta\le1$.
The remainder $g$ is integrable against the dominating radial measure. The local pair cost uses $|v_i-v_j|^{-8/3}$ in three dimensions.

The [second moment](../FengWangKac/KacProcessMeanSquare.lean) is at most $C(t-s)$.
Use this bound for the first part of the split and boundedness of the test for the second.
[Theorem `fourth_moment`](../FengWangKac/KacProcessFourthMoment.lean) gives

$$
\mathbb E[(Y_t-Y_s)^4] \le C(t-s)\delta
\qquad (0\le s\le t,\ t-s\le\delta^4).
$$

On $[0,M]$ the [time grid](../FengWangKac/KacGridScale.lean) has spacing $256^{-n}$.
With $\delta=4^{-n}$ and threshold $(3/4)^n$, the probability that any adjacent increment exceeds the threshold is at most $CM(64/81)^n$.
[Borel–Cantelli](../FengWangKac/KacGridEdges.lean) gives simultaneous control on every integer horizon.
The [chaining estimate](../FengWangKac/KacGridTelescope.lean) gives a continuous [grid limit](../FengWangKac/KacGridContinuity.lean).
A [separate argument](../FengWangKac/KacGridFixed.lean) recovers the original value almost surely at each fixed time.

## Returning to all particle coordinates

Fixed-time conservation provides a [single energy bound on the countable grids](../FengWangKac/KacProcessGridEnergy.lean) for almost every sample.
Thus the [localized coordinates](../FengWangKac/KacProcessProbe.lean) with one sufficiently large integer cutoff control every [configuration increment](../FengWangKac/KacProcessGridRegular.lean) on that sample.
The [continuous version](../FengWangKac/KacProcessVersion.lean) agrees almost surely at each fixed time. [Finite histories](../FengWangKac/KacProcessModification.lean) therefore have the same laws.
The integrated identity for this version and path continuity give [simultaneous conservation](../FengWangKac/KacProcessContinuous.lean) for all nonnegative times.
[Weak uniqueness](../FengWangKac/KacProcessInitial.lean) identifies the marginals with the particle densities in the original theorems.
