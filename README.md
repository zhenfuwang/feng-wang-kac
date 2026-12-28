# Kac's particle approximation

A Lean 4 formalization of work by Xuanrui Feng and Zhenfu Wang. The first paper is
[*Quantitative Kac's particle approximation for the Landau equation with Coulomb interactions*](https://arxiv.org/abs/2612.05077v1).
Section and result numbers for the original paper refer to arXiv v1.

**Original Landau results.** [`original_paper_estimates`](FengWangKac/OriginalPaper.lean) proves Theorems 1.3 and 1.5, Corollary 1.4 and Proposition 1.6 for a given Landau solution in the class below. It also proves existence and uniqueness for the weak particle equation at the product datum. The [proof guide](docs/ProofGuide.md) records the hypotheses, the integrability issue in Proposition 3.5 and the precise scope of the probabilistic results.

**Improved finite-time result.** [`inverse_particle_rate`](FengWangKac/SharpInverseParticle.lean) proves $\sup_{0\le t\le T} H_N(t)\le A e^{CT}/N$ for the same solution class, with $A,C$ independent of $N$ and $T$. The [proof](docs/InverseParticle.md) controls the radial component of the flux separately and avoids a logarithmic loss.

**Local upper bounds.** [`local_rate_of_sobolev`](FengWangKac/SharpSobolevRate.lean) proves the finite-time bounds $D_k\le K_T(k/N)^2$ and $d_{N,k}\le\sqrt{2K_T}\,k/N$ for weak initial logarithmic derivatives. The constant depends only on $L_0,L_1,L_2,T$. Here $D_k$ is the total relative entropy of the first $k$ particles. The [local entropy guide](docs/SharpLocal.md) traces the proof and the scope of the initial-data assumptions.

**Optimality.** For every centered non-isotropic Gaussian of energy three and $T>0$, [optimal_local_rates](FengWangKac/SharpOptimalLocal.lean) gives matching lower bounds $d_{N,k}(t_*)\ge b\,k/N$ and $D_k(t_*)\ge (b^2/2)(k/N)^2$. The same $t_*\in(0,T]$ and $b>0$ work for all sufficiently large $N$ and all $1\le k\le N$. The [proof](docs/SharpLocal.md#matching-lower-bounds) treats the first marginal by a short-time expansion and larger blocks by conservation of total momentum.

**Global second moment.** The [same Gaussian example](FengWangKac/SharpSquareContrast.lean) satisfies the optimal entropy bounds and has exponentially growing full likelihood second moment in $N$ at every sufficiently late fixed time. The [variance criterion](docs/SharpLocal.md#why-a-global-square-bound-can-fail) also applies to non-Gaussian data.

**Boltzmann equation.** [particle_limit](FengWangKac/BoltzmannParticleLimit.lean) constructs the weak particle law for $-3<\gamma\le 0$ under a Gaussian upper bound. It proves $L^1$ convergence at each time, exchangeability and preservation of the joint momentum and energy law. The [Boltzmann guide](docs/Boltzmann.md) also covers the first equation of the hierarchy, the two expressions for entropy production and the [integrated balance on invariant regions](FengWangKac/BoltzmannEntropyBalance.lean). The [bounded-frequency estimates](FengWangKac/BoltzmannBoundedFrequency.lean) include negative infinite production and the square-root bound for finite gain norm. For cutoff Maxwell molecules [maxwell_continuum](FengWangKac/BoltzmannWildDensity.lean) constructs the solution from a Gaussian convolved with a subgaussian measure. Its [weighted relaxation estimate](FengWangKac/BoltzmannWeightedRelaxation.lean) controls two derivatives uniformly in the angular cutoff. The [finite-time entropy rate](FengWangKac/BoltzmannMaxwellRate.lean) holds for every solution in the cutoff class. For $0\le\tau<a/2$ the [Maxwell theorem](FengWangKac/BoltzmannMaxwellTheorem.lean) gives $\sup_{t\ge0} H_N(t)\le K(a,\tau)/N$ without angular cutoff. It includes the [existence and uniqueness proof](docs/Boltzmann.md#removing-the-angular-cutoff-for-maxwell-molecules) for the conservative reference solution. The [Bobylev–Krook–Wu solutions](FengWangKac/BoltzmannBKWTheorem.lean) satisfy the same rate for every initial temperature $3/5<T_0<1$. The [marginal bound](FengWangKac/BoltzmannMaxwellMarginals.lean) is uniform in time. [Sharpness](FengWangKac/BoltzmannMaxwellSharpness.lean) holds at every positive time for anisotropic convolution data. For $-3<\gamma\le0$ the [soft potential theorem](FengWangKac/BoltzmannSoftTheorem.lean) proves $H_N(t)\le(e^{Ct}-1)/N$, uniqueness and all marginal bounds for [regular solutions](docs/Boltzmann.md#soft-potentials). For $-3<\gamma\le-2$ the [local theorem](FengWangKac/BoltzmannLocalTheorem.lean) constructs the conservative solution and gives all these estimates on a common positive interval for [Maxwellian initial data with a bounded positive profile and three bounded derivatives](docs/Boltzmann.md#a-conservative-solution-and-the-local-entropy-estimate) under a two-sided power law near grazing angles. The [small-change production estimate](FengWangKac/BoltzmannSmallChanges.lean) allows two distinct Gaussian exponents and logarithmic derivatives growing at the rates assumed in Section 9. For very soft potentials the [integrated large-change gain criterion](docs/Boltzmann.md#the-integrated-gain-criterion) yields $K/N$ on finite intervals, in particular when $A<2a$ in the Gaussian bounds. The [short-time estimate](docs/Boltzmann.md#short-time-entropy-and-dissipation) controls entropy relative to the initial product and the integrated dissipation uniformly in particle number and cutoff. The [matching lower bound](docs/Boltzmann.md#a-single-schwartz-datum-for-the-lower-bound) constructs one centered Schwartz initial density of energy three. For every admissible bounded weak reference solution with an $O(t)$ increment in $L^1$, the normalized entropy is at least $c(\log N)^3/N$ at a sequence of shrinking times. [Retaining only large changes](docs/Boltzmann.md#retaining-only-large-changes) gives the same obstruction with a globally constructed positive reference density. The [second moment of the matching reference](docs/Boltzmann.md#second-moment-of-the-matching-reference) gives a sixth-power cost in the velocity radius under a local comparison of the pair likelihood. The [time dependent comparison](docs/Boltzmann.md#evolution-of-the-matching-reference) bounds entropy on the conditioned energy sector for pair likelihoods satisfying the stated clock and finite difference estimates. For regular very soft solutions the [short-time bound](FengWangKac/BoltzmannCubicRate.lean) improves the logarithmic factor to $(1+\log N)^3$ up to time $\min(T,N^{-5/6})$. For the [Schwartz example](docs/Boltzmann.md#the-classical-schwartz-case), the upper and lower bounds match on this time window for a given weighted classical solution. The same example [forces eighth-power growth](docs/Boltzmann.md#the-time-integrated-gain-obstruction) of the time-integrated large-change coefficient in the velocity radius. It also violates the proposed production estimate [at a fixed time for static tests](docs/Boltzmann.md#a-static-obstruction-to-the-production-estimate) and [after integration along the conditioned flows](docs/Boltzmann.md#integrated-production-along-the-actual-particle-flows). The [cutoff hard-potential theorem](FengWangKac/BoltzmannHardPotential.lean) gives the finite-time rate for $0<\gamma\le1$ under two-sided Gaussian bounds on the reference solution. The [hard-sphere theorem](FengWangKac/BoltzmannSphereTheorem.lean) gives a uniform bound $P e^{-r\sqrt{\log N}}$ and estimates every marginal under the [cited continuum inputs](docs/Boltzmann.md#continuum-inputs).

**Very soft potentials at large times.** [Uniform entropic chaos](FengWangKac/BoltzmannLongTheorem.lean) gives convergence on the full time axis for the entropy per particle and each fixed marginal. The [proof and hypotheses](docs/Boltzmann.md#uniform-entropic-chaos-for-very-soft-potentials) distinguish the regular reference solution, Fisher monotonicity and the cited averaging theorem from the estimates proved in Lean.

## Original estimates

Let $H_N(t)=N^{-1}H(F_N(t)\mid f_t^{\otimes N})$ be the relative entropy per particle. Write $d_{N,k}(t)=\lVert F_{N,k}(t)-f_t^{\otimes k}\rVert_1$ for the distance of the first $k$ particles from the product. For every $N\ge 1$, $1\le k\le N$ and $t\ge 0$, [`OriginalRates`](FengWangKac/OriginalRates.lean) gives

$$
H_N(t)\le \frac K N e^{Kt\sqrt{\log N}},\qquad
d_{N,k}(t)\le 2\sqrt K\sqrt{\frac{k}{N}}\,e^{Kt\sqrt{\log N}/2}.
$$

The same theorem gives bounds uniform over all nonnegative times.

$$
\sup_{t\ge 0} H_N(t)\le D e^{-d(\log N)^{1/5}},\qquad
\sup_{t\ge 0}d_{N,k}(t)\le D\sqrt k\,e^{-d(\log N)^{1/5}}.
$$

The constants depend only on $H_0,I_0,L_0,L_1,L_2$ in [Assumption 1.2](FengWangKac/Initial.lean). The proof includes the intermediate inequalities $H_k(t)\le H_N(t)$ and $d_{N,k}(t)\le \sqrt{2kH_k(t)}$ for every block size, with $H_k$ the relative entropy per particle of the marginal.

### Which solutions are covered?

- **Landau equation.** Supply a nonnegative solution on $t\ge 0$, jointly continuous through zero, smooth for $t>0$, with the initial data of Assumption 1.2. At positive times it has unit mass, satisfies the [nondivergence equation](FengWangKac/LandauNondivergence.lean) $\partial_t f=(a*f):D^2 f+8\pi f^2$ and has [locally bounded Fisher information](FengWangKac/MassFisherNorms.lean) on each $0<t\le T$. The local bounds may depend on the solution. The proof gives uniform Gaussian bounds and bounds of order $\langle v\rangle$ and $\langle v\rangle^2$ for the logarithmic gradient and Hessian, including at time zero. [Uniqueness](FengWangKac/LandauNondivergenceRates.lean) holds within the class. Existence of a global Landau solution is outside this theorem.
- **Equivalent continuity formulation.** [OriginalPaperTopology](FengWangKac/OriginalPaperTopology.lean) uses continuity into $C_0$ and $L^1$ together with nonnegativity, the smooth positive-time equation and the initial data. It derives mass conservation and the Fisher bound, and proves pointwise uniqueness.
- **Particle equation.** For each $N$, [KacWeakUniqueness](FengWangKac/KacWeakUniqueness.lean) constructs a solution and proves uniqueness up to equality almost everywhere at each time. The estimates apply to every [weak density solution](FengWangKac/Conservation.lean) starting almost everywhere from $f_0^{\otimes N}$. Particle Fisher bounds, symmetry and entropy contraction follow from the equation and initial datum.

## Selected proof entry points

| Topic | Lean results |
| --- | --- |
| §1.2, mean-field limit | [OriginalPropagation](FengWangKac/OriginalPropagation.lean) gives uniform entropic and strong marginal convergence, weak convergence of the marginal laws and convergence in probability of the empirical measures. [EmpiricalRate](FengWangKac/EmpiricalRate.lean) gives a uniform deviation bound. |
| §1.2, conservation and the generator | [KacMomentumEnergy](FengWangKac/KacMomentumEnergy.lean) proves joint conservation in law. [KacPathDiffusion](FengWangKac/KacPathDiffusion.lean) proves simultaneous pathwise conservation from an integrated martingale identity and continuity. [KacPathForward](FengWangKac/KacPathForward.lean) recovers the master equation for absolutely continuous one-time laws. |
| §2, one-particle estimates | [Lemma 2.1](FengWangKac/PreliminaryEstimates.lean) uses only $H_0,I_0,L_0$ and the requested moment order. [Initial Hessian control](FengWangKac/InitialHessianBound.lean) works without continuity of the initial Hessian. With the corresponding higher initial derivatives, [Proposition 2.6](FengWangKac/OrderedInitial.lean) and [Lemma 2.7](FengWangKac/LandauHigherInitial.lean) cover every finite order through time zero. |
| §3, energy localization | [Lemma 3.3](FengWangKac/HighEnergyEntropy.lean) bounds the weighted high-energy entropy by $C(L_0)e^{-2N}$. [Lemma 3.4](FengWangKac/LowEnergyWeak.lean) applies to every weak solution from the localized product datum. |
| §§4–5, defect | [Pair identities](FengWangKac/PairDefectSolution.lean), [rare events](FengWangKac/RareEventExtended.lean) and [Proposition 5.8](FengWangKac/Coercivity.lean) enter the [defect estimate](FengWangKac/LowEnergyDefect.lean). Coercivity includes repeated velocities and singular covariance matrices. |
| §6, uniform time | [Equilibrium relaxation](FengWangKac/SectionSixEquilibrium.lean), the [three-tail inequality](FengWangKac/SectionSixTail.lean), [change of reference](FengWangKac/SectionSixReference.lean) and [time comparison](FengWangKac/SectionSixComparison.lean) give the [cutoff argument](FengWangKac/SectionSixCutoff.lean). |

**Scope of Proposition 3.5.** The [extended inequality](FengWangKac/ExtendedDefect.lean) covers arbitrary low-energy probability densities at every nonnegative reference time. Its [finite case](FengWangKac/DefectAllTimes.lean) uses a distributional relative score. A [two-particle counterexample](FengWangKac/DefectObstructionDissipation.lean) at the paper's energy threshold has finite entropy and finite collision cost computed from the pointwise score, yet both signs of the defect have infinite integral. The [proof guide](docs/ProofGuide.md#the-domain-of-proposition-35) explains the distinction.

## Build and verify

Install [elan](https://github.com/leanprover/elan). Lean and mathlib are pinned to v4.24.0.
Run these commands in the repository root.

```sh
lake exe cache get
lake build
lake test
```

If the default mathlib cache is unreachable, this release also supports `USE_FRO_CACHE=1 lake exe cache get`.
To build only the coercivity proof and its dependencies, use `lake build FengWangKac.Coercivity`.

[Checks.lean](Checks.lean) traverses the dependencies of declarations in every project module imported by [FengWangKac.lean](FengWangKac.lean). It rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`, including the axiom generated by an unfinished proof. Explicit mathematical hypotheses are visible in the theorem statements and require separate review.

## Research sequence

1. **Original Landau–Coulomb paper.** The estimates and the mean-field limit are verified with the scope and corrections described above. The [proof guide](docs/ProofGuide.md) covers Sections 1–6.
2. **Sharper Landau bounds.** The finite-time inverse-particle and local upper bounds are verified, including the weak logarithmic derivatives in the local entropy manuscript. Matching lower bounds for anisotropic Gaussian data and the example of an exponentially growing likelihood second moment are verified.
3. **Boltzmann.** The particle limit, bounded-region entropy identities, bounded-frequency production estimates, the cutoff Maxwell corollary, the finite-time cutoff hard-potential proposition, the hard-sphere transfer to all times, the [localized](docs/Boltzmann.md#localized-exponential-estimates) and [additive](docs/Boltzmann.md#additive-exponential-estimate) exponential estimates, the [multiplicative entropy estimate](docs/Boltzmann.md#multiplicative-entropy-estimate) and the [Maxwell particle moment bounds](docs/Boltzmann.md#maxwell-particle-moments), the uniform noncutoff Maxwell estimates and sharpness, the regular soft-potential theorem, local existence for very soft potentials with a single Maxwellian weight, the [small-change estimate](docs/Boltzmann.md#small-velocity-changes), the [finite-time logarithmic rate](docs/Boltzmann.md#the-fourth-root-theorem-and-the-finite-time-logarithmic-rate), the inverse-particle refinement under the integrated gain criterion, the [short-time dissipation bound](docs/Boltzmann.md#short-time-entropy-and-dissipation), the [logarithmic lower bound](FengWangKac/BoltzmannPacketTheorem.lean) and the [short-time cubic bound for regular solutions](docs/Boltzmann.md#the-short-time-cubic-bound-for-regular-solutions) are verified for *From Kac's particle system to the Boltzmann equation by relative entropy*.

The later manuscripts are research references. Their source files are kept outside this repository.
