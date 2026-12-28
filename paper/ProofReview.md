# Mathematical review of the Kac–Landau manuscript

[Original source e34c5f7](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex) · [Revised source 95ea484](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex) · [Revised PDF](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.pdf) · [All changes](https://github.com/zhenfuwang/feng-wang-kac/compare/e34c5f78f15611b2712a83d12d3c4630c1f65caf...95ea4842a62c6d70983141f4bd97506fe3762796) · [Theorem index](README.md)

## Assessment

The two principal estimates retain their stated rates after revision. Under (W) the total entropy of a block of size $k$ is at most $K_T(k/N)^2$ on a prescribed finite time interval. Under (C) the full entropy per particle is at most the smaller of $Ae^{Bt}/N$ and $C\exp[-c(\log N)^{2/5}]$. The second estimate gives a uniform upper bound $kC\exp[-c(\log N)^{2/5}]$ on the total entropy of the block. The matching lower bounds use one positive time for all blocks and all sufficiently large particle counts for each nondegenerate anisotropic Gaussian of the stated mass, mean and energy. They would be false at equilibrium.

The main risks in the original proof were passage through singular sets, differentiation at the initial trace, and implicit use of estimates outside their stated ranges. The revisions below address them. This is an AI-assisted mathematical review for the authors. A Lean check establishes the stated theorem in its formal setting. Proofs in prose, including the alternative constructions in the appendices, still require mathematical judgment.

## Corrections that affect the proof

1. **Commutator and uniqueness.** In [Appendix A](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L4208-L4295) the original estimate $|E_X|^2\le C u(\bar j_\varepsilon*U)$ gives no uniformly integrable majorant under an $L^1$ assumption on $U$. The proof now uses $B''(u)|E_X|^2\le C(\bar j_\varepsilon*U)$. Local $L^1$ convergence on the right gives uniform integrability. Almost everywhere convergence and Vitali's theorem control exactly the error left by the convex test. The mollifier is removed before the diagonal and energy cutoffs.
2. **Anisotropy and traces.** The bounds in [the introduction](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L490-L507) concern a quadratic form. The radial and tangential directions need not be eigenvectors. The construction in [Appendix B](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L4733-L4805) uses local comparison to obtain the trace bounds. It does not assume continuity of the highest derivative at the initial time.
3. **Domain and normalization.** The signed defect in [Section 5](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L1587-L1726) is integrated only after both signs are controlled. A pointwise logarithmic derivative can miss a distributional boundary term. For the finite case the weak score gives $2\int Q/|v_i-v_j|\le\int|\nabla_iQ|$. The full defect differs from its normalized version by a factor $N$. The empirical flux omits the diagonal and retains its conditional bias $-J(v_i)/N$.
4. **Zero densities and changes of measure.** In [Section 2](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L726-L855) the inequality $\Lambda(b,t)\le(b-t)^2/t$ for $b\ge0$ and $t>0$ replaces a second-derivative argument at a possible zero. Conditional likelihood estimates are averaged under the actual block law. In [Section 14](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L3698-L3823) the logarithm used to change references is integrable before the entropy difference is taken.
5. **The entropy increment.** In [Section 12](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L3345-L3487) two supporting planes, frozen at opposite ends of each time interval, give the exact increment including the initial time. The centered pair term, response and column integral carry $(N-1)/N$. The mean flux left after adding the reference term carries $1/N$. The centered identity requires $N\ge2$. The inverse-moment bound for the quantitative estimate requires a larger threshold. These assertions have separate formal proofs.
6. **Short times.** With $h=0$ the moving exponent gives $D_{N,N}(t)\le A_1 t e^{B_1t}$ under (W) in [Corollary 9.2](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L2542-L2568). This input makes the remainder in [Lemma 15.1](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L3891-L4004) small as $N\to\infty$ and $t\downarrow0$ without coupling the two limits. An estimate merely bounded near zero would not give that conclusion.
7. **Angular Fisher estimate.** The original trace upper bound was correct. In an intermediate revision an expansion omitted one square from an equality. The [correction](https://github.com/zhenfuwang/feng-wang-kac/commit/0613b30c32ec61353bd65984634b556f78d0127d) preserves the bound. With $\alpha=\operatorname{tr}A$ and $\beta=\operatorname{tr}B$, [the angular calculation](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L4296-L4329) now uses $-4\beta(2\beta-\alpha)=\alpha^2-(2\beta-\alpha)^2-4\beta^2$. Both remainders have the required sign.

## What the Lean comparisons establish

The [original index](CheckPaper.lean) checks 124 theorem names from the [main development](https://github.com/zhenfuwang/feng-wang-kac/blob/11b48b5da8a3d8418d5e9650860d2732603ef3c9/README.md). The [supplement](ReviewChecks.lean) checks 25 additional results. Both traverse axiom dependencies and allow only `propext`, `Classical.choice` and `Quot.sound`. The two direct proofs of the block bounds are compared with the original theorems by equality of the entire Lean types, including their hypotheses and the order of their quantifiers.

- **Initial statements.** Borel tests, a common time for all blocks, the two entropy upper bounds and the extended second moment. [`empirical_bound`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L1557) · [`gaussian_block_lower`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L1626) · [`simultaneous_entropy_bounds`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L1646) · [`second_moment_eq`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L1687)

- **Weak data at small times.** The positive power gap, the factor of time, the entropy and singular moment estimates, the joint limit and the short-time expansion. [`reciprocal_gap`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L1735) · [`entropy_with_time_factor`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L1755) · [`control_of_sobolev`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L1817) · [`singular_source_of_sobolev`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L2034) · [`short_time_of_sobolev`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L2055)

- **Shifted entropy.** The factor four replaces the sufficient factor 25 in the original comparison. The proof includes a zero marginal density. [`shifted_bounds`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L101) · [`first_entropy_comparison`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L117)

- **Increment at the trace.** The original one-sided estimate is complemented by the reverse bound. Both endpoints and spatial exhaustion use the same weak evolutions. [`compact_chain_eq`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L223) · [`first_chain_eq`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L344) · [`first_chain_from_solution`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L359) · [`exact_first_chain_of_sobolev`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L512)

- **Centering the increment.** All five spatial integrals exist separately almost everywhere in time. The combined rate is integrable in time. The particle score is the one used in the power estimate. [`Fixed.centered_almost_everywhere`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L2567) · [`centered_chain_of_sobolev`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L2616)

- **Action and regularity.** The bound retains the integral of the anisotropic action to the full horizon together with the entropy at any earlier time. The exponent is $\eta=(p-1)/200$. [`Trace.differences`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L877) · [`measurable_action`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L922) · [`comparison_with_action`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L956) · [`smoothed_action_of_sobolev`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L1164)

- **Transfer to the original law.** The direct argument works at the original time origin and selects one trajectory for all finite horizons. The earlier formal argument passes through positive time shifts. [`direct_rates_of_sobolev`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L1263) · [`direct_rates_from_law`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L1320) · [`direct_rates_all_horizons`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L1594)

- **Angular derivatives.** The exact trace identity and its bound hold for arbitrary ordered arrays in dimension three. [`angular_trace_eq`](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/ReviewChecks.lean#L2081)

## Where the written arguments still differ

- **Section 2.** The article works directly on the reference probability space, including spaces with atoms. The formal proof transports a velocity-space estimate to standard Borel spaces.
- **Sections 5 and 6.** The article estimates the selected flux directly. The project also tracks a velocity cutoff and absorbs a remainder before removing the cutoff.
- **Sections 8–14.** The manuscript permits a fixed smooth, even probability mollifier supported in the unit ball. The Lean estimates use the project's fixed kernel. Section 11 states two estimates for a class of measurable kernels. The formal statements cover the collision kernels needed in the proof. Section 14 proves moments for every fixed finite order. The formal transfer only uses particular orders.
- **Section 15.** The text computes the continuum increment directly and symmetrizes the kernel. The supplementary argument identifies the same increment by taking the particle limit with symmetric kernels.
- **Appendix A.** The form construction, the angular heat approximation and the stochastic integral using a Moore–Penrose inverse differ from the implicit steps and noise completion in the formalization. The common assertions concern existence of a stochastic realization and uniqueness of the weak density equation. No pathwise uniqueness claim is made.
- **Appendices B and C.** The article includes analytic proofs of regularization, the initial traces and the one-parameter bound for the high-energy contribution. The comparison here concerns the required hypotheses, uniformity of the estimates and conclusions. An identical discretization or the same intermediate constants are unnecessary for these conclusions.

## Review by source line

The 154 entries below cover all 4,248 lines of the original TeX file, in order and without overlap. Each entry links to the original lines reviewed together. A link at the start of each section gives the corresponding revised passage. A blank separator belongs to the preceding section, and the last entry includes the closing command. Equation and theorem numbers refer to the revised paper. Line coverage is a check on the scope of this review, independent of the correctness of any mathematical deduction.

### Front matter

[Revised lines 1–96](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L1-L96)

- [1–60](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1-L60) **Preamble and conventions.** Verified the embedded macros, theorem counters and revision reference. The supplementary file is identified separately. The PDF uses the same title and author order as the source.

- [61–70](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L61-L70) **Title and scope.** Kept the discussion-draft status and the author order of arXiv:2612.05077v1. The system is homogeneous, three-dimensional and Coulomb.

- [71–92](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L71-L92) **Abstract.** Separated the upper bound for general data from sharpness for nondegenerate anisotropic Gaussians. Distinguished the one-particle dynamical estimate from the static moment bound. Checked the rate and all-time exponents against the main statements.

### 1. Introduction and results

[Revised lines 97–573](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L97-L573)

- [93–110](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L93-L110) **Interpretation.** The upper rate implies chaos for any $o(N)$ block. Sharpness requires special data. Changes in one-velocity covariance force changes in distinct-particle correlations through conservation of total momentum.

- [111–137](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L111-L137) **Operator signs.** The flux of $b$ equals $-8\pi$, while $a$ has zero normal trace on spheres. Checked the distributional identities and the factor two from differentiating the relative coordinate in the unordered generator.

- [138–152](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L138-L152) **Weak formulation.** The time identity holds at every nonnegative time. Spatial integrability holds almost everywhere in time and local integrability applies to the resulting scalar. No exchangeability assumption enters uniqueness.

- [153–178](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L153-L178) **Initial laws.** Compared the weak logarithmic derivatives, the Hessian operator norm and the representative with the original definitions. The pointwise gradient is locally Lipschitz under (C) by the mean value theorem.

- [179–202](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L179-L202) **Entropy and distance.** The mass inside $B_3$ gives a uniform starting value for the lower Gaussian. Computed $I_0\le4L_1^2$ and checked absolute integrability of the initial entropy. The full entropy per particle is $H_N=D_{N,N}/N$, while $D_{N,k}$ measures the entire block.

- [203–229](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L203-L229) **Theorem 1.1.** The supplementary direct proofs have the same full types as the original fixed-horizon and all-horizon theorems. The lower statement chooses a single time, threshold and constant for all blocks. Stationary data are excluded from the sharpness claim.

- [230–253](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L230-L253) **Theorem 1.2.** Combined both estimates pointwise in Lean using the two-time comparison. Derived both original estimates, including the first one at $N=1$, where the square root of the logarithm vanishes. The improved uniform exponent applies to the full entropy per particle. The separate bound with a factor of time for weak data is proved in Corollary 9.2.

- [254–275](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L254-L275) **Theorem 1.3(i).** Checked the uniqueness classes, the positive-time profile, pointwise derivatives for (C) and ordered differentiability at the last order. Matrix norm changes enter only dimensional constants.

- [276–299](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L276-L299) **Theorem 1.3(ii).** Checked the pair-noise sign and covariance, the empty generator, the time quantifier in conservation and the scope of uniqueness. The uniqueness assertion concerns solutions of the density equation.

- [300–328](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L300-L328) **Corollary 1.4.** Expanded the empirical variance. Proved the Borel-test extension in the supplement. Jensen and Tonelli apply before Chebyshev. Convergence against compact tests to a probability gives tightness. Uniformity is a supremum over one-time probabilities.

- [329–341](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L329-L341) **Empirical characterization.** Conditioning on different labels gives the fixed block law. A repeated label has probability at most $\binom{k}{2}/N$ and costs at most two in a bounded test. Tensor tests and tightness determine the limit.

- [342–364](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L342-L364) **Proposition 1.5.** The second likelihood moment can be infinite. Verified the extended identity in Lean. The example covariance has trace three and a directional variance above two. The positive threshold is independent of particle number.

- [365–377](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L365-L377) **Bias example.** Computed the moments of the translated product. Independence makes all dependence costs vanish while the one-particle entropy is $1/(2N)$.

- [378–430](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L378-L430) **Background.** Separated the mean field diffusion, the hierarchy, the particle models and the comparison with the original estimates. No later proof invokes a conjectured rate from this discussion.

- [431–447](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L431-L447) **Anisotropy.** Replaced the eigenvector claim by directional quadratic form bounds. Radial and tangential directions need not be eigendirections for general data. The affine family has dimension four when at least two velocities differ.

- [448–459](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L448-L459) **Static outline.** The conditional remaining sample has $N-j$ particles. The conditional likelihood control is averaged against the first block.

- [460–485](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L460-L485) **Defect outline.** Wrote the empirical flux with denominator $N$ and the omitted diagonal. Its conditional product mean is $-J(v_i)/N$. The dual weight and removal of pairs with both labels marked match Sections 5–6.

- [486–506](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L486-L506) **First marginal outline.** Specified localization of the tilted law and the transition from a varying exponent to the fixed one. Checked absorption of the term linear in the action norm and the surviving factor $(N-1)/N$.

### 2. The entropy of an exchangeable block

[Revised lines 574–906](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L574-L906)

- [507–538](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L507-L538) **Finite entropies and conditional laws.** The direct proof uses probability products, including the empty block. Symmetrization makes the conditional laws exchangeable almost surely. Checked the support of the pair and the integrability of both marginal logarithms before applying the chain rule.

- [539–560](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L539-L560) **Pair test.** Specified symmetry and measurability. Both partial means vanish after centering. The constants are independent of the base probability, including atomic laws.

- [561–579](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L561-L579) **Moment expansion.** Every surviving index occurs at least twice. Recorded the interpolation weights and checked the power of the sample size for Hilbert space valued variables.

- [580–601](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L580-L601) **Random split.** The inclusion probability for an ordered pair is at least $1/4$. Checked strong measurability and the two applications of the even-moment estimate. Interpolating the row norm costs $K^{1/2-1/q}$.

- [602–630](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L602-L630) **Row entropy.** Identified the conditional logarithm and its integrability. Conditioning on each label gives $m(m-1)$. The binomial moments use the product reference before changing measure.

- [631–672](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L631-L672) **Exceptional coordinates.** Verified the entropy on rows with a zero marginal, the partial logarithm test and the count of ordered pairs in the exceptional set. The two Cauchy–Schwarz factors cost at most $C_qA^2$ and $CA^{1/2}$.

- [673–707](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L673-L707) **Truncated difference.** Separated lost rows and lost columns and expanded the centering correction. Replaced the Taylor argument at possibly zero joint density by $\Lambda(b,t)\le (b-t)^2/t$. The absorption exponent $3q/(2(q-1))$ is at most two.

- [708–729](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L708-L729) **Large density.** Checked the correction from the two marginal means. For threshold $l\ge16$ the linear contribution is at most $X/4$ apart from the row cost. The remaining dyadic sum converges for every chosen finite $q$.

- [730–763](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L730-L763) **Averaging.** Chose an intermediate exponent so that the pair bound is linear in the conditional $L^p$ norm, as in Lean. Its denominator cancels exactly under the marginal. Summed explicitly for small blocks and checked $k=1$ and $k>N/2$ separately.

- [764–771](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L764-L771) **Convexity.** Only finite full entropy is required for the second differences to be nonnegative. This gives the independent block projection estimate.

### 3. The conservative evolution and entropy identities

[Revised lines 907–1063](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L907-L1063)

- [772–835](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L772-L835) **Particle law.** Restricted the contraction statement to densities. Distinguished Hardy at a moving partner from the same inequality at an arbitrary fixed center. The latter applies also for $N=1$.

- [836–895](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L836-L895) **Entropy balance.** Specified where the signed defect exists. The logarithm of a vanishing cutoff contributes a conserved integral, and its angular derivative vanishes on the positive set. The two bounds on the pair gradient give the integrable geometric mean.

- [896–919](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L896-L919) **Moving exponent.** Required a $C^1$ path of exponents as in the integrated Lean rule. Pointwise differentiability alone would not guarantee absolute continuity. The tilted score is multiplied by $p$, hence $Z\mathcal J=4\int \omega G\Gamma_N(R^{p/2})$.

### 4. Uniform estimates for the Landau flow

[Revised lines 1064–1579](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L1064-L1579)

- [920–957](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L920-L957) **Order of estimates.** Local derivative bounds on subintervals before first passage suffice for all cutoff integrations. The energy gradient difference is radial. The same cancellation removes the Maxwellian from the entropy production.

- [958–987](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L958-L987) **Fisher variation.** Defined the integrated multiplier pairing before differentiating in space. Verified the pair-to-single factor two and the $O(\eta^2)$ boundary contribution. This avoids assuming an integrable third derivative at the initial face.

- [988–1001](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L988-L1001) **Ellipticity.** A slab estimate for the mass on a fixed ball bounds the moment about a plane containing $v$. Combining with the energy estimate preserves the tangential weight.

- [1002–1034](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1002-L1034) **Moment growth.** Recomputed the transposed numerator, including both drift contributions. The separated region pays for $M_{j-3}$, the comparable region costs $M_{j-4}$ and the near region uses the entropy dissipation.

- [1035–1062](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1035-L1062) **Covariance.** Specified integrability and expanded the mixed matrix terms. The nonnegative term is $2\lVert B\rVert_{\mathrm{HS}}^2-\mathrm{tr}(B^2)$ under the three orthogonality conditions. Restoring the affine modes costs $M_5$.

- [1063–1094](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1063-L1094) **Relaxation before the Gaussian estimate.** Kept the unnormalized Gaussian logarithmic Sobolev term $m\log m\le0$. The choices $100$ and $1/12$ give a loss of $3/10$ in the differential inequality and yield uniform moments by Pinsker.

- [1095–1129](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1095-L1129) **Stopping level.** Exhibited the inequality at the maximum and chose the level above the short-time scalar bound as well as the threshold from the inverse-square and fourteenth moments.

- [1130–1165](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1130-L1165) **Gaussian bounds.** The moment of order $4j+9$ suffices for the pointwise tail of order $j$. The lower barrier uses the polynomial relaxation already proved. There is no invocation of the later stretched exponential estimate.

- [1166–1233](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1166-L1233) **Score.** Verified the direction in the differentiated kernel is frozen. The radial cutoff gives $A[\nabla\chi]/\chi=O(x^{-5})$ on the annulus, which compensates for $Y=O(x^2)$.

- [1234–1310](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1234-L1310) **Higher derivatives.** Included the full subset in Leibniz's rule. Checked the uncut lower-order quantity absorbs the uncut error of the top order. Traces use a fixed spatial ball before the cutoff radius tends to infinity.

- [1311–1329](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1311-L1329) **Large time.** Integrated the differential inequality at fixed $R$ before choosing $R$ as a function of the final time. This gives the exponent $2/5$ without a derivative of a moving radius.

### 5. The collision defect and the four conserved modes

[Revised lines 1580–1910](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L1580-L1910)

- [1330–1374](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1330-L1374) **Signed potential.** Restricted the definition to its actual domain. The total defect is $N$ times the normalized defect in Lean. A finite-cost density has a distributional relative score.

- [1375–1401](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1375-L1401) **Singularity at coincidence.** Testing with $z/\sqrt{|z|^2+\delta^2}$ gives $2\int Q/|z|\le\int|\nabla_i Q|$. The derivative of a radial cutoff is annihilated by the projection. The mean-field divergence cancels its centering term.

- [1402–1427](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1402-L1427) **Pointwise counterexample.** Recomputed both factors of two for the covariance $\operatorname{diag}(2,4/5,4/5)$. The singular term of the normalized defect is $3(3e_1^2-1)/(5r)$. The angular part of the pointwise logarithmic derivative loses the radial singularity. Both signs have infinite integral.

- [1428–1448](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1428-L1448) **Pair bounds.** Checked both orientations, use of the Hessian when speeds are comparable, and the radial component removed by tangency.

- [1449–1481](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1449-L1481) **Affine projection.** Explained which quantities are uniquely determined even at common velocities. Checked the covariance normalization and the factor $Nm^2/2$.

- [1482–1500](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1482-L1500) **Coercivity.** Checked the inverse quadratic form on the good set, including the radial term and the factor $\langle v\rangle$.

- [1501–1532](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1501-L1532) **Exceptional configurations.** Tracked the $4\Gamma_N/N$ cost and the square of the energy cutoff. The event of small covariance or mass pays for an order-$N$ bound. The argument covers one particle.

- [1533–1587](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1533-L1587) **Divergence and entropy.** Separated the regular affine term from the discrete selection of the remaining pairs. Expanded the integration by parts within the smooth covariance cutoff. The exponential estimate is used with a signed, integrable defect by truncation.

### 6. Selecting pairs by the empirical tail energy

[Revised lines 1911–2135](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L1911-L2135)

- [1588–1630](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1588-L1630) **Marked particles.** A cubic bound alone does not yield the Gaussian exponential estimate. The smallest marked bracket supplies the extra denominator. Checked the choice of $6b$ and the sum over markings.

- [1631–1656](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1631-L1656) **Pair selection.** Added the two orientations before deleting marked pairs. Verified the bound in terms of the least unmarked speed for the retained pairs.

- [1657–1697](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1657-L1697) **Row concentration.** Fixed the pivot before integrating the remaining independent variables. Conditioning on the entire mark set could destroy the centering. Checked both tail regimes, the deterministic cap and the diagonal correction.

- [1698–1727](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1698-L1727) **Removing truncation.** Checked Jensen with the realized energy. Added the link to the velocity cutoff argument in Lean. At fixed particle count the empirical terms agree on the energy ball for large radii. The derivative of the cutoff in the mean term has a Gaussian tail. The final estimate is uniform in the particle count.

- [1728–1753](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1728-L1753) **Initial time.** Verified the range of the radius and the normalizations for the original estimate. Justified the logarithmic mollification with uniform envelopes, local score convergence and almost everywhere convergence of weak Hessians. The correction to the relative score vanishes in the collision form.

### 7. Full entropy on finite and infinite time intervals

[Revised lines 2136–2314](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L2136-L2314)

- [1754–1776](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1754-L1776) **Energy split.** Used a concrete transition with two smooth square roots. Matched the half-tilt and threshold in Lean. The spare half of the exponential absorbs the energy weight, and both masses are positive.

- [1777–1804](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1777-L1804) **Discarded entropy and Gronwall.** Separated the immediate two-sided Gaussian estimate from the one-parameter estimate of Appendix C. Keeping the subtraction of one gives the short-time total entropy bound $C(t+Ne^{-2N})$.

- [1805–1839](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1805-L1839) **Two references.** Checked both directions of the Rényi estimate and the power $1/2$. Proved integrability of the log likelihood ratio under the testing law before subtracting the entropies. The particle argument needs only contraction.

- [1840–1856](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1840-L1856) **Switching time.** At $(\log N)/(2B)$ the first bound is $A/\sqrt N$. Checked the competing stretched exponential, absorption of the power and $N=1$. The prior exponent $1/5$ follows by enlarging constants.

- [1857–1880](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1857-L1880) **Growing blocks.** Verified the entropy factor $k$ and the square root in the distance. The two growth conditions are sufficient bounds. Sharpness concerns a fixed horizon.

- [1881–1908](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1881-L1908) **Growth of the second moment.** Expanded both Laplace transforms to third-order remainder uniformly in time. The sign is set by $\sigma_0-2\sigma_t$. Verified the application of conserved momentum, the infinite integral convention and the covariance example.

### 8. Smoothing the reference and the initial product

[Revised lines 2315–2409](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L2315-L2409)

- [1909–1926](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1909-L1926) **Two different smoothings.** Recorded the change in energy. Only the initial product is mollified for the particle equation. The continuum profile is mollified at each time.

- [1927–1954](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1927-L1954) **Profile and ratios.** Identified the probability weights for the derivative ratios. Evenness removes the linear term. The pointwise ratio estimate passes to time zero by continuity, without choosing a Hessian on a null set.

- [1955–1977](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1955-L1977) **Vector and scalar commutators.** Expanded both covariances. Moving one derivative to the density gives a uniform derivative bound on the drift. Both error estimates use the precise polynomial power two from the formal statement.

- [1978–1988](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1978-L1988) **Centering and exponential test.** The scalar error is centered under the smoothed profile. Used its linear growth inside the exponential and its order-$h$ bound outside it. Independence costs $Nh^2$.

### 9. A likelihood moment and its dissipation

[Revised lines 2410–2577](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L2410-L2577)

- [1989–2006](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L1989-L2006) **Power and score.** Checked the $p^2/4$ normalization against the Lean power loss. The full definition of `AllPowers` includes integrated dissipation at zero smoothing as well as positive smoothing.

- [2007–2031](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2007-L2031) **Uniform energy tail.** Fixed a common interval of powers from the Gaussian bounds. Enlarging the threshold absorbs an exponential in the particle count. Proved the lower bound on the truncated moment before dividing.

- [2032–2054](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2032-L2054) **Tilt estimate.** Used smooth squares for both cutoffs. Verified Fisher finiteness and a common exceptional time set. The inner entropy costs at most an additional $\log2$, and the outer bound uses only the energy tail.

- [2055–2071](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2055-L2071) **Moving exponent.** Checked integrability of the cutoff logarithm and the sign of its contribution. The lower dissipation coefficient follows from $1/q-1/4\ge1/4$. The differential equation cancels the derivative in the exponent.

- [2072–2087](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2072-L2087) **Fixed exponent.** The convex secant has a strictly positive gap uniform in time. Integrated once more at the fixed exponent. Justified both monotone exhaustion and passage to the indicator version of the angular identity without differentiating a discontinuous density. Retaining the horizon in the moving estimate gives Corollary 9.2, including the exact initial value, as checked in the supplement.

- [2088–2096](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2088-L2096) **Choice of length.** The exponent precedes the choice of smoothing length. With $\eta=(p-1)/200$ and $h=N^{-1/2-\eta}$ one has $Nh^2=N^{-2\eta}\le1$.

### 10. Common translations and estimates at small separation

[Revised lines 2578–2845](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L2578-L2845)

- [2097–2140](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2097-L2140) **One-coordinate regularity.** Made the positive smoothing radius explicit. Interpolating the one-coordinate likelihood gives Gaussian integrability for the sum density. Checked the order loss for each product of derivative ratios.

- [2141–2170](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2141-L2170) **Common translations.** Proved differentiation by translation in $L^1$, identified the conditional expectation of each derivative ratio and obtained a single continuous representative by spatial embedding at each order. The pointwise lower bound may depend on particle count.

- [2171–2204](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2171-L2204) **Short distances.** Chose the derivative order before the particle count. Verified the rescaled Sobolev estimate, including the derivative of the fractional density and the need for moments through order $q+2$.

- [2205–2231](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2205-L2231) **Large endpoint.** The lower comparison is local to a ball around this endpoint. Taylor subtraction controls the gradient of the remainder and equivalence of polynomial norms controls the other term. The weighted norm of the average is exact by Fubini.

- [2232–2256](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2232-L2256) **Two small endpoints.** Checked both segment alternatives. The inequality $N^2 X^{4-q}\le N^{-4}$ controls the singular factor. Verified the Gaussian tail loss and the exponent $6\eta\le1/(2m)$.

- [2257–2281](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2257-L2281) **Two moment matrices.** Distinguished scalar affine observations from vector translations and dilation. The covariance follows by minimizing over the scalar intercept. Retaining the weighted mean gives the cube of the least eigenvalue.

- [2282–2310](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2282-L2310) **Inverse moments.** Checked the original four-label argument by successive conditional distances and disjoint groups. Replaced it by the formal fixed-direction and annulus argument. The bound at exponent $1/8$ is uniform even for a small slope. Four powers pay for the volume around a minimizing direction. Tonelli also excludes a singular matrix. The group is deterministic or chosen independently.

- [2311–2320](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2311-L2320) **Affine divergence.** Verified the two matrix bounds by the exact product $BB^{\mathsf T}=I+v\otimes v$. The divergence is bounded and has zero reference mean.

### 11. Dual estimates for centered pair observables

[Revised lines 2846–3310](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L2846-L3310)

- [2321–2373](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2321-L2373) **Statements.** Specified measurability and the two different uses of the affine map and a kernel. The final two inequalities are proved in the text for kernels satisfying metric bounds. The indexed Lean theorems give the collision kernels used later. The manuscript averages the rate over $N$ labels.

- [2374–2397](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2374-L2397) **Conditional moments.** Specified the shared auxiliary variables, finite first reference and marginal moments of the weight, and the sample threshold giving inverse moments through order $8m$.

- [2398–2430](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2398-L2430) **Random denominator.** Extended the convex function to zero, conditioned on the shared variables and used swaps only under the product law. Verified the exact expectation of the denominator with the likelihood weight and the conditional single-coordinate estimate.

- [2431–2467](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2431-L2467) **Two choices of coordinate.** Expanded the counting argument for the first orientation. Conditional Rosenthal bounds the other orientation. The factor from the third group uses an inverse moment of order $3m$.

- [2468–2502](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2468-L2502) **Far pairs.** Checked ordered inclusion probabilities and both projected inverse metrics. The singularity $1/|z|^2$ has a uniform conditional integral, also with polynomial weights in the integrated variable. Only higher moments need truncation.

- [2503–2514](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2503-L2514) **Near pairs.** Distinguished the difference majorant from its square. Volume gives $N^{-3/2}$ at every required moment, hence the permissible conditional scale $N^{-1-1/(2m)}$.

- [2515–2549](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2515-L2549) **Compensating fields.** Verified the exact affine moment and the inverse powers $3+2$ in the dual cost. Differentiating the inverse costs $1/|J|$ after summation. Used Hölder for the inverse and centered average since they can be dependent.

- [2550–2601](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2550-L2601) **Primary estimate.** Tangency and antisymmetry give the missing moment. Each half is compensated on the other half. Verified the $5m$ inverse moment and the two separate applications of the likelihood weight before division by $N$.

- [2602–2649](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2602-L2649) **Other estimates.** Checked both centerings and the order of the transpose. The score square gives $1/N$ only after averaging over the distinguished label. The last term uses the independent group with conditional moment of order $N^{-2m}$.

- [2650–2679](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2650-L2679) **Admissible weak tests.** Proved square integrability at fixed particle count. Applied slicing in the active variables for measurable external coefficients. Regularized the inverse and bounded the removal of both cutoffs by an $L^2(P)$ majorant using $4p'\le8m$.

### 12. The first marginal entropy balance

[Revised lines 3311–3553](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L3311-L3553)

- [2680–2702](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2680-L2702) **Scalar comparison and spatial derivatives.** The draft uses the stronger factor four. Verified both sides at zero and on the two sides of one. The new Lean proofs `shifted_bounds` and `first_entropy_comparison` also cover the quadratic bound and the actual marginal.

- [2703–2724](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2703-L2724) **Weak marginal flux.** Retained the factor $(N-1)/N$ by counting orientations of unordered pairs. The energy cutoff and radial holes have zero contribution to the angular derivative. Explained marginalization of the weak score and integrability in time.

- [2725–2752](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2725-L2752) **Rate decomposition.** Recomputed the two projections of the scalar term, transposed the cross term, and justified conditional scores for square-integrable tests. The column is centered against the reference. The residual mean flux has coefficient $1/N$. The original `Balance.identity` invokes a large sample size through its frame. `Fixed.centered_almost_everywhere` and `centered_chain_of_sobolev` in the supplement verify the integrability and regrouping for every $N\ge 2$ at admissible smoothing scales.

- [2753–2775](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2753-L2775) **Chain rule at both endpoints.** The original `Evolution.chain` only supplies an upper bound. Replaced the abbreviated time-convolution argument by two frozen tangent planes and checked exhaustion for the particle and reference fluxes separately. `ReviewChecks.lean` proves the exact increment for the smoothed system through time zero even under weak logarithmic initial bounds. The text controls the principal pair test by the fixed-count Gaussian envelope and a marginal moment. The formal proof can group the terms before using the collision dissipation.

- [2776–2790](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2776-L2790) **One-coordinate errors.** Extended the weighted Cauchy–Schwarz bound to the full sum density with the exponential coming from the commutation estimate. This justifies the use of the vector error against the first marginal.

- [2791–2817](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2791-L2817) **Coercivity and near contribution.** Used the fixed-center form of Hardy for the marginal and convexity of Fisher information for the convolution. Combined the ball mass and tail bound before applying the second Cauchy–Schwarz inequality.

- [2818–2826](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2818-L2826) **Far contribution.** Displayed the drift sign after integration by parts in the partner variable. The derivative of the radial cutoff is annihilated and the outer boundary costs $O_d(1/R)$.

### 13. Cancellation of the radial flux

[Revised lines 3554–3690](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L3554-L3690)

- [2827–2843](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2827-L2843) **Scope of the cancellation.** Stated the restriction to the chosen scale, large particle counts, and almost every time with finite power loss.

- [2844–2872](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2844-L2872) **Skew matrix estimates.** Computed the row divergence explicitly. The matrix $A_0$ represents the anisotropic metric. Expanded the radial remainder with its signs and the power four for the polynomial envelope. Checked against `Skew.bounds`.

- [2873–2901](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2873-L2901) **Centering and integration by parts.** Expanded the divergence of the transposed skew field, using only symmetry of the Hessian. Its conditional mean against the reference is zero, which identifies the double centering. Checked the cutoff and score integrability by the marginal moments.

- [2902–2924](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2902-L2924) **Retained action.** Separated the two linear terms and the small remainder. Proved time integrability before using the accumulated action. The new `smoothed_action_of_sobolev` gives the full estimate with the action integrated to $T$ and the entropy evaluated at arbitrary $t$. The original `smoothed_first_rate` gives the entropy bound. Lean uses the fixed project kernel.

### 14. Return to the original law

[Revised lines 3691–3846](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L3691-L3846)

- [2925–2959](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2925-L2959) **Product likelihood comparison.** Wrote the Markov conditional expectation giving contraction. The text's direct expansion of an arbitrary even power charges at least two occurrences per active label and at least one per factor. Checked the factorial tail. The Lean transfer needs only a fixed finite moment.

- [2960–2978](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2960-L2978) **Correct power and duality.** Verified the Cauchy–Schwarz splitting at $(1+p)/2$ and the denominator estimate for the single group of all labels. No inverse-matrix threshold applies. A bounded truncation of the likelihood difference proves integrability as well as the bound.

- [2979–2990](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2979-L2990) **Scalar transfer.** Checked the three regions including the endpoints $a=0$ and $b=0$. The coefficient six on the quadratic term suffices, agreeing with `entropy_log_cutoff`.

- [2991–3008](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L2991-L3008) **Changing the reference.** Displayed the shifted moment order under the correct measure and the threshold $6/\alpha$ giving the cubic tail. The entropy test contributes a second copy of the smoothed-reference entropy and a quadratic likelihood cost.

- [3009–3024](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3009-L3024) **All particle counts and blocks.** The bound on the extra logarithm is independent of the particle count. Jensen gives the small-count case before the static estimate. `ReviewChecks.lean` now proves the direct route in `direct_rates_of_sobolev` and `direct_rates_from_law`, including the original law up to null sets.

- [3025–3045](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3025-L3045) **Positive time shifts.** The original `local_rate_of_sobolev` uses a decreasing sequence of positive time slices. Checked uniform bounds for small shifts, product and marginal contraction, and lower semicontinuity with both measures varying. Uniform suprema are taken after the fixed-time limit.

### 15. Sharpness for anisotropic Gaussians

[Revised lines 3847–4084](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L3847-L4084)

- [3046–3075](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3046-L3075) **Generator and quadratic tests.** Expanded the divergence, including the factor two in the derivative of the relative coordinate. Counted unordered pairs and used the energy cutoff on the sum of tests. Checked the initial source by Gaussian domination.

- [3076–3095](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3076-L3095) **Uniform remainder.** The joint limit allows independent thresholds for count and time. Lean's `Lower.Sample.error` uses the factor $N-1$, equivalent to $N$ for convergence here. Symmetrization handles nonsymmetric kernels.

- [3096–3114](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3096-L3114) **Marginal rows.** Applied the Hellinger test with the inverse-square moment on both sides. Continuous compact tests inherit convergence by approximation, without inheriting the linear rate for smooth tests.

- [3115–3130](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3115-L3130) **Centered source.** The two time-dependent rows have a uniform approximation at zero and the constants integrate to zero. In the moment expansion every surviving label appears at least twice. Counted the $N(N-1)$ oriented pairs explicitly.

- [3131–3141](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3131-L3141) **Initial entropy drop.** Corollary 9.2 gives $D_{N,N}(t)\le Ct$ at small times directly under (W). The original short-time theorem assumes `InitialDensity`. The supplement proves the joint limit and the uniform expansion from the weak trace. Interpolation is under the varying product laws.

- [3142–3169](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3142-L3169) **Singular approximation.** The quotient has value two at one and sublinear growth at infinity. Its bound makes the particle contribution small first. The reference error then vanishes by uniform Gaussian domination. Integrated with the exact $N-1$ coefficient on a common time interval.

- [3170–3195](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3170-L3195) **Strict bias.** The Gaussian score is the gradient of the test. A sum of eigenvectors for distinct eigenvalues certifies strict negativity. Used the right derivative at zero and intersected intervals before choosing a single positive time.

- [3196–3210](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3196-L3210) **All block sizes.** Determined the single off-diagonal covariance by expanding the conserved momentum at block size $N$. Used the separate first-label test and wrote a common strictly positive constant for the gap.

- [3211–3235](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3211-L3235) **Lower bounds in both metrics.** Bounded the block fourth moments under the particle law with the correct conjugate exponent. Cauchy–Schwarz against the absolute difference and the entropy upper bound yield a linear distance lower bound. Pinsker has the required direction.

### Appendix A. Construction and uniqueness for the master equation

[Revised lines 4085–4552](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L4085-L4552)

- [3236–3264](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3236-L3264) **Normalization.** The change to relative velocity gives $D_{ij}=2\nabla_z$. The factor $4/(N r^3)$ and the zero flux through the pair sphere agree with the divergence generator.

- [3265–3293](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3265-L3293) **Form domain.** Proved commutation first on the form domain, then through the resolvent. In the diagonal capacity bound the only nonzero contributions use two distinct relative coordinates.

- [3294–3322](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3294-L3322) **Weak and nonlinear tests.** A compact smooth test need not belong to the operator domain. Localized each pair separately, proved convergence in the form pairing, and gave an integrable time bound for the nonlinear tests including the initial endpoint.

- [3323–3362](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3323-L3362) **Commutator.** Corrected an overstatement of local $L^1$ convergence. Only $B''(u)\lvert E_X\rvert^2$ has the convergent majorant used here. The unweighted square would need additional control. The rotation identity fixes the sign of the kernel.

- [3363–3393](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3363-L3393) **Unique weak densities.** Factored the three cutoff errors before taking the mollifier, diagonal and energy limits in that order. The Maxwellian comparison uses the conserved energy law, including for solutions without pointwise bounds.

- [3394–3450](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3394-L3450) **Angular variation.** Retained the order of the angular derivatives and calculated the skew commutator. The original upper bound is valid. In expanding the trace identity one must keep both $-(2\mathrm{tr} B-\mathrm{tr} A)^2$ and $-4(\mathrm{tr} B)^2$. The supplement checks the exact sum. The even spectral gap gives $12/5>9/4$, the threshold from the radial square.

- [3451–3494](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3451-L3494) **Approximation.** Separated the fixed-rate heat step from the singular limit. Used local compactness of square roots to pass Fisher information at each fixed time. The particle count stays fixed throughout.

- [3495–3515](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3495-L3515) **Transition laws.** Constructed probability kernels from a countable lattice, using stationarity to rule out loss of mass. Absolute continuity of every restricted law handles exceptional sets at finitely many times.

- [3516–3543](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3516-L3543) **Continuous modification.** Checked the fourth-power coefficients and the integrability of $r^{-8/3}$ in three dimensions. A separate argument at each real time makes the patch from rational times a modification.

- [3544–3577](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3544-L3577) **Stochastic equation.** Localized with initial energy events. The matrix integral with the pseudoinverse is defined by truncation in the bracket norm. Complementary projections give independent Brownian coordinates without a bound on the inverse or an assumption of pathwise uniqueness.

### Appendix B. Construction and traces for the nonlinear equation

[Revised lines 4553–4918](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L4553-L4918)

- [3578–3617](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3578-L3617) **Explicit regularization.** Specified support, the stopping mesh and the normalization of the three square-root columns. Spatial differentiation does not act on the square root of the amplitude in the integration variable.

- [3618–3642](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3618-L3642) **Stability.** Only the average of the two displaced jets costs $1+O(\tau)$. Added the second-order tensor coefficient, time modulus and limiting-stop argument.

- [3643–3667](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3643-L3667) **Preliminary bounds.** The first contact argument gives a trace bound before mass conservation is available. The lower comparison is local to the ball where the initial convolution was not cut off.

- [3668–3691](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3668-L3691) **Differentiate the cut equation.** Retained a factor of $\chi_R$ in the first coefficient derivative. The remaining factor of $\chi_R$ comes from Young's inequality, so no division by a vanishing diffusion is required.

- [3692–3714](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3692-L3714) **Positive-time smoothing.** Localized the differentiated kernel and displayed the two weights, their derivative costs, the time increments and the radii in the iteration. The constants are independent of the final radius.

- [3715–3733](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3715-L3733) **Coulomb limit.** Limited the differentiated equation to times strictly before the stop. Polynomial domination justifies iteration in time after the singular integral limit. Smoothness at any prescribed terminal time uses a longer horizon.

- [3734–3764](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3734-L3764) **Initial trace.** The quadratic barrier is local in the center, while the bound on the limiting ratio is uniform. No convergence of the highest initial derivative is used.

- [3765–3785](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3765-L3785) **Uniqueness.** The weighted comparison for two bounded solutions now includes the comparison at infinity and the connection to continuity in the two norm topologies.

- [3786–3820](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3786-L3820) **Fisher class.** Showed the undifferentiated reaction cancels after transferring both derivatives to a compact test. The rescaled Taylor remainder gives a compact gradient trace with constants allowed to depend on the compact set.

- [3821–3844](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3821-L3844) **Uniform local cylinder.** Displayed how the localization error $d^{-2}$ is absorbed by the height $b$ at the weighted maximum. The uniform bound on the initial gradient suffices even if convergence of the local trace depends on the ball.

### Appendix C. The high-energy estimate with one initial parameter

[Revised lines 4919–5207](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L4919-L5207)

- [3845–3869](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3845-L3869) **Uniformity in the initial parameter.** Checked the example ruling out a common lower Gaussian, the normalization of the two entropies and the precise threshold from the energy tilt.

- [3870–3883](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3870-L3883) **Gaussian comparison.** Identified the stationary upper envelope explicitly. The retained decay uses $\log B_L\le B_L$. No lower bound on the discarded mass enters the constants.

- [3884–3909](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3884-L3909) **Short-time Fisher bound.** Recomputed the two integrations by parts, including the net reaction $-4\pi\int f^{3/2}$. Checked that the restarted moment and gradient bounds use only the upper initial parameter. The proof uses intervals split at $\tau$ while the formal late bound already starts at $\tau/2$.

- [3910–3935](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3910-L3935) **Moving ball.** Gave a radius controlled by energy and the restarted gradient estimate. Completing the square gives the fifth power. The Gaussian comparison integrates it for each label with total factor $N$.

- [3936–3976](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3936-L3976) **Heat path.** Checked all three endpoints, both signs of the heat derivative, the drift after one integration by parts, and the inverse weight from Young's inequality.

- [3977–3996](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3977-L3996) **Heat costs.** Proved the integrated and pointwise estimates for both $x^3$ and the $x^4$ of the formal integrated estimate. Localized the entropy identity before passing to both limits, keeping constants independent of any lower envelope.

- [3997–4017](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L3997-L4017) **Kernel differences.** The derivative of the square root of a Gaussian density costs $s^{-1/2}$ in weighted $L^2$. The line between the two centers stays inside their maximum bracket.

- [4018–4042](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L4018-L4042) **Pair singularity.** Checked $N^{-2}$ from averaging and the pair rate. Each label occurs $N-1$ times. Only a two-coordinate Gaussian estimate for $|z|^{-2}$ is needed, with no factor depending exponentially on $N$.

- [4043–4064](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L4043-L4064) **Varying tests and normalization.** A fixed-test identity almost everywhere cannot be restricted to a curve without justification. Applied the weak equation on time partitions, then removed the energy cutoff. The factor three is the speed of particle time. Contraction on the discarded branch removes its absolute entropy.

- [4065–4078](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L4065-L4078) **Status of the text.** The formal development, its pinned revision, the origin of the draft and the separate mathematical status of alternative arguments are identified.

### References

[Revised lines 5208–5381](https://github.com/zhenfuwang/feng-wang-kac/blob/95ea4842a62c6d70983141f4bd97506fe3762796/paper/Kac-Landau.tex#L5208-L5381)

- [4079–4094](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L4079-L4094) **Bibliography and first sources.** Checked keys against the text. Matched the duality work to the arXiv record and the Maxwellian result to its DOI.

- [4095–4118](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L4095-L4118) **Relaxation, particle schemes and entropy dissipation.** Compared author and article data with DOI records. Updated the assigned volume and article number of the hierarchy paper.

- [4119–4143](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L4119-L4143) **Jump models and the authors' work.** Checked the qualitative Du preprint separately from the quantitative paper added in revision. The latter gives Theorem 1.1 and Remarks 1.3–1.4. Its unordered jump rate gives a different finite-particle angular clock. The unpublished entropy-chain manuscript is identified as such.

- [4144–4178](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L4144-L4178) **Continuum and semigroup references.** Checked the identifiers for the comparison and form methods. Hamilton motivates a quotient, while the differential inequalities are proved in the manuscript. The Gaussian logarithmic Sobolev inequality is used for the standard Gaussian.

- [4179–4215](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L4179-L4215) **Foundations and rates.** Checked the original kinetic references, order of normalized entropy, and the cited drift and diffusion regimes. The Lacker comparison concerns the size of the block rate.

- [4216–4248](https://github.com/zhenfuwang/feng-wang-kac/blob/e34c5f78f15611b2712a83d12d3c4630c1f65caf/paper/Kac-Landau.tex#L4216-L4248) **Weak convergence and uniqueness.** Checked the identifiers for the remaining works. The approximation in Tabary uses an interaction regularized as a function of particle number. The weak convergence argument is given in the text.

## Reproducing this review

The exact source snapshots have the following SHA-256 digests.

- Original TeX `4c8278b5b79956bc079670b734167a65a9a311bb25d89b444a0819f9a82872a7`
- Revised TeX `80cd97aa7cc47c1aa0509c69f3ac6022eac85975bc1ac03697b84773481bfacf`
- Revised PDF `2874c4fa4f00bb4e1d1d24000fae4b79d32106c32bf30c2be28ccf8c4c79cb57`
- Supplementary Lean source `0da1a66635c5479ea2f16b2cc86a05adacfc64b1dff168797dc9e69792e9ae5e`

In a checkout with the pinned dependencies, run `make -C paper check` from the project root. This builds and tests the project and runs both manuscript checks. Run `make -C paper pdf` for the three-pass PDF build. The [index](README.md) gives the toolchain and individual commands.
