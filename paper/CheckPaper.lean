import FengWangKac
import Lean.Util.CollectAxioms

/-!
# Theorem index for the Kac–Landau manuscript

Run from the project root with 'lake env lean paper/CheckPaper.lean'.
Each quoted name resolves an existing declaration in the imported project.
The index covers the statements and selected proof ingredients in paper/README.md.
The check concerns their Lean proofs. The typeset prose requires separate review.
-/

open Lean

run_cmd do
  let names : Array Name := #[
    -- 1.1  Optimal bounds from weak logarithmic derivatives
    ``FengWangKac.Sharp.rates_from_law,
    ``FengWangKac.Sharp.local_rate_of_sobolev,
    -- 1.1  The same Gaussian, time and particle threshold for every block
    ``FengWangKac.Sharp.optimal_from_initial,
    ``FengWangKac.Sharp.sharp_local_lower,
    -- 1.2  Classical data and the two estimates in arXiv v1
    ``FengWangKac.original_from_initial,
    ``FengWangKac.original_rates,
    -- 1.2  Exponential time dependence of the inverse-particle estimate
    ``FengWangKac.Sharp.inverse_from_initial,
    ``FengWangKac.Sharp.rates_from_initial,
    -- 1.2  The later switching time and the exponent 2/5
    ``FengWangKac.Sharp.logarithmic_switch,
    ``FengWangKac.Sharp.uniform_from_initial,
    -- 1.3(i)  Construction, uniqueness and the two continuity topologies
    ``FengWangKac.Landau.reference,
    ``FengWangKac.Landau.flow_unique,
    ``FengWangKac.Landau.flow_topology,
    -- 1.3(i)  Uniqueness under the alternative norm assumptions
    ``FengWangKac.IsClassicalLandauSolution.local_norms_of_mass_fisher,
    ``FengWangKac.landau_unique_of_continuity,
    -- 1.3(i)  Weak logarithmic derivatives and the initial representative
    ``FengWangKac.Sharp.SobolevLaw.representative,
    ``FengWangKac.Sharp.SobolevData.flow,
    ``FengWangKac.Sharp.SobolevData.unique,
    -- 1.3(i)  Uniform derivative estimates of arbitrary finite order
    ``FengWangKac.Landau.higher_from_initial,
    -- 1.3(ii)  The weak equation for all positive particle counts
    ``FengWangKac.InitialDensity.exists_unique_weak_kac,
    ``FengWangKac.Sharp.SobolevData.exists_unique_kac,
    -- 1.3(ii)  Continuous Markov realization and pair noises
    ``FengWangKac.KacProcess.dynamics_from_initial,
    ``FengWangKac.KacProcess.sde_from_initial,
    -- 1.3(ii)  Rates on these one-time laws and the smoothed process
    ``FengWangKac.KacProcess.stochastic_rates_from_initial,
    ``FengWangKac.Sharp.stochastic_rates_from_law,
    -- 1.4  Empirical probabilities and weak chaos
    ``FengWangKac.Empirical.variance_le,
    ``FengWangKac.OriginalRates.empirical_uniform,
    ``FengWangKac.propagation_from_initial,
    ``FengWangKac.weakChaos_iff_empiricalLaw,
    -- 1.5  Directional variance criterion and explicit counterexample
    ``FengWangKac.Sharp.Square.second_moment_growth,
    ``FengWangKac.Sharp.Square.Growth.divergence,
    ``FengWangKac.Sharp.Square.Growth.failure,
    ``FengWangKac.Sharp.Square.example_from_initial,
    -- 2.1–2.3  Relative entropy on standard Borel spaces and the pair estimate
    ``FengWangKac.Sharp.Borel.static_kl,
    ``FengWangKac.Sharp.pair_bound,
    ``FengWangKac.Sharp.local_entropy,
    -- 3.1  Stationarity, comparison and Fisher information
    ``FengWangKac.maxwellian_stationary,
    ``FengWangKac.IsWeakKacSolution.product_envelope,
    ``FengWangKac.EnergyLocallyBounded.fisher_information,
    -- §3  Localized entropy, pair identity and varying powers
    ``FengWangKac.low_energy_entropy_evolution,
    ``FengWangKac.LowEnergyEntropyEvolution.pair_formula,
    ``FengWangKac.Sharp.PowerBalance.chainRule,
    -- §4  Dissipation and the initial trace
    ``FengWangKac.Landau.Stage.Run.entropy_identity,
    ``FengWangKac.LocalLandauInputs.fisher_antitone,
    ``FengWangKac.IsClassicalLandauSolution.upper_trace,
    -- §4  Bounds independent of time and relaxation
    ``FengWangKac.preliminary_estimates,
    ``FengWangKac.LandauUpperTrace.uniform_estimates,
    ``FengWangKac.SectionSix.three_tail,
    ``FengWangKac.SectionSix.equilibrium,
    -- 5.1  The improved spatial inequality and the extended original estimate
    ``FengWangKac.Sharp.static_defect,
    ``FengWangKac.extended_defect_estimate,
    -- 5.2  The singular two-particle obstruction
    ``FengWangKac.DefectObstruction.obstruction_at_threshold,
    -- §5  Projection versus coefficients
    ``FengWangKac.projected_unique,
    ``FengWangKac.projection_constant,
    ``FengWangKac.projection_coefficients_unique,
    -- §5  Coercivity with a tangential term
    ``FengWangKac.anisotropic_coercivity,
    ``FengWangKac.Sharp.coercivity,
    -- 6.1  Energy of marked labels and removal of pairs
    ``FengWangKac.Sharp.crowded_estimate,
    ``FengWangKac.Sharp.removed_cost,
    ``FengWangKac.Sharp.retained_tail,
    -- §6  Radial fluctuations and weighted averaging
    ``FengWangKac.Sharp.radial_partition,
    ``FengWangKac.Sharp.ConditionalBound.entropy,
    ``FengWangKac.Sharp.projected_cost,
    -- §7  Initial error and integration in time
    ``FengWangKac.Sharp.weak_entropy_with_initial_bound,
    ``FengWangKac.Sharp.entropy_comparison,
    -- §7  Two changes of reference and the estimate at two times
    ``FengWangKac.IsWeakKacSolution.product_maxwellian_contraction,
    ``FengWangKac.SectionSix.reference,
    ``FengWangKac.SectionSix.comparison,
    -- 8.1  Convolution and comparison with the original density
    ``FengWangKac.Sharp.smoothing_of_sobolev,
    -- 9.1  One power for all counts at fixed horizon
    ``FengWangKac.Sharp.powers_from_law,
    ``FengWangKac.Sharp.AllPowers.power_bound,
    -- 10.1  Common translations and regularity of the marginal
    ``FengWangKac.Sharp.smder_of_sobolev,
    -- 10.2  A bound on short differences
    ``FengWangKac.Sharp.Difference.control,
    ``FengWangKac.Sharp.Difference.all_pairs,
    ``FengWangKac.Sharp.Difference.sample_bound,
    -- 10.3  Inverse moments and projection on a sample
    ``FengWangKac.Sharp.ell_subsample,
    ``FengWangKac.Sharp.coercivity_affine,
    -- 11.1  Centered pair estimates for the two ranges of distances
    ``FengWangKac.Sharp.Ghost.pair_test,
    ``FengWangKac.Sharp.DualFlux.far_envelope,
    ``FengWangKac.Sharp.DualFlux.near_envelope,
    -- 11.1  The three dual estimates
    ``FengWangKac.Sharp.DualFlux.Frame.primary_rate,
    ``FengWangKac.Sharp.DualFlux.Frame.secondary_rate,
    ``FengWangKac.Sharp.DualFlux.Frame.tertiary_rate,
    -- §12  First entropy, its increment and the flux decomposition
    ``FengWangKac.Sharp.First.compare,
    ``FengWangKac.Sharp.First.Evolution.chain,
    ``FengWangKac.Sharp.Balance.identity,
    -- 12.1  Response of the single marginal
    ``FengWangKac.Sharp.Balance.response_action,
    ``FengWangKac.Sharp.Balance.rate,
    -- 13.1  Skew matrix bounds and cancellation
    ``FengWangKac.Sharp.Skew.bounds,
    ``FengWangKac.Sharp.Skew.centered_bound,
    ``FengWangKac.Sharp.DualFlux.Frame.centered_rate,
    -- 13.2  Choice of scale and smoothed first-marginal rate
    ``FengWangKac.Sharp.Balance.choose_moment,
    ``FengWangKac.Sharp.smoothed_first_rate,
    -- 14.1  Transfer and the time-shift argument
    ``FengWangKac.Sharp.transfer_of_sobolev,
    ``FengWangKac.Sharp.local_rates_of_reference,
    ``FengWangKac.Sharp.slice_rates_limit,
    -- 15.1  Joint short-time and large-particle limit
    ``FengWangKac.Sharp.Lower.Control.kernel_limit,
    ``FengWangKac.Sharp.Lower.Control.short_time,
    -- §15  Strict sign and separation for a single quadratic form
    ``FengWangKac.Sharp.Lower.Anisotropic.pairMean_neg,
    ``FengWangKac.Sharp.Lower.Control.separation,
    -- §15  Conservation, block observables and the lower bound
    ``FengWangKac.Sharp.Lower.conserved_covariances,
    ``FengWangKac.Sharp.Lower.block_distance,
    ``FengWangKac.Sharp.Lower.Bounds.matching,
    -- A  Reciprocal contraction and uniqueness in the weak class
    ``FengWangKac.IsWeakKacSolution.reciprocal_contraction,
    ``FengWangKac.IsWeakKacSolution.unique_product,
    -- A  Conservation in law and the forward equation
    ``FengWangKac.IsWeakKacSolution.momentumEnergyLaw_eq,
    ``FengWangKac.KacPathIdentity.forward,
    -- A  Pathwise conservation and oriented noises
    ``FengWangKac.KacPathIdentity.ae_momentumEnergy,
    ``FengWangKac.KacProcess.Sample.equation,
    ``FengWangKac.KacProcess.sde_of_gaussian,
    -- B  Regularized evolution and the global solution
    ``FengWangKac.Landau.Walk.existence,
    ``FengWangKac.Landau.Cut.Extraction.equation,
    ``FengWangKac.Landau.global_solution,
    -- B  Initial gradient and uniqueness
    ``FengWangKac.IsClassicalLandauSolution.initial_gradient_estimate,
    ``FengWangKac.IsClassicalLandauSolution.unique_of_local_norms,
    ``FengWangKac.eq_of_common_first_marginals,
    -- C.1  The high-energy bound with one parameter
    ``FengWangKac.energy_branch_entropy,
    -- C.1  Fisher regularization and positivity away from zero
    ``FengWangKac.LocalLandauInputs.fisher_after_short,
    ``FengWangKac.LocalLandauInputs.lower_after_short,
    ``FengWangKac.high_energy_entropy_after_short,
    -- C.1  Heat estimates and the comparison at short times
    ``FengWangKac.ShortHeat.estimate,
    ``FengWangKac.ShortLog.particle_ends,
    ``FengWangKac.ShortMiddle.middle,
    ``FengWangKac.ShortLog.short_comparison
  ]
  let env ← getEnv
  for name in names do
    unless (`FengWangKac).isPrefixOf name do
      throwError "Unexpected namespace for {name}"
    unless wasOriginallyTheorem env name do
      throwError "The expected theorem {name} was not found"
  let visit : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, result) := (visit.run env).run {}
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for axiomName in result.axioms do
    unless allowed.contains axiomName do
      throwError "Unexpected axiom dependency {axiomName}"
  logInfo m!"Checked {names.size} manuscript references with dependencies {result.axioms}"
