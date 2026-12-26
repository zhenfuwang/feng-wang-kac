import FengWangKac.MovingTest
import FengWangKac.GaussianFloor
import FengWangKac.LandauMass
import FengWangKac.IMS
import FengWangKac.MarginalRates

/-!
# Connecting the Landau solution to the entropy estimates

The finite barrier supplies positivity. The logarithmic gradient estimate
then gives a uniform Gaussian floor. The full defect
estimate follows from the localized entropy pair and the two velocity
estimates at almost every positive time. All constants are chosen before
the particle count, the flow, and the observation time.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

/-- Common numerical bounds for a class of classical solutions. -/
structure LandauBounds where
  A : ℝ
  α : ℝ
  G : ℝ
  H : ℝ
  A_pos : 0 < A
  α_pos : 0 < α

/-- Current one-particle inputs, including both forms of the equation. -/
structure ClassicalInputs (a : InitialBounds) (b : LandauBounds)
    (u : ℝ → Velocity → ℝ) : Prop where
  initial : InitialDensity a (u 0)
  classical : ∃ σ, IsClassicalLandauSolution u σ
  upper : ∀ t, 0 ≤ t → ∀ᵐ v ∂volume, u t v ≤ b.A * exp (-b.α * ‖v‖ ^ 2)
  flux : ∀ t, 0 < t → FluxBounds (u t) b.G b.H
  divergence : ∀ t, 0 < t → LandauFluxEquationAt u t

namespace ClassicalInputs

variable {a : InitialBounds} {b : LandauBounds} {u : ℝ → Velocity → ℝ}

theorem space (h : ClassicalInputs a b u) (t : ℝ) (ht : 0 < t) :
    ContDiff ℝ (1 + 1) (u t) := h.classical.choose_spec.space t ht

theorem continuous (h : ClassicalInputs a b u) (t : ℝ) (ht : 0 ≤ t) : Continuous (u t) := by
  rcases ht.eq_or_lt with rfl | ht
  · exact h.initial.continuous
  · exact (h.space t ht).continuous

theorem time_continuous (h : ClassicalInputs a b u) (v : Velocity) :
    ContinuousOn (fun t => u t v) (Ici 0) :=
  h.classical.choose_spec.continuous.comp
    (continuous_id.prodMk (continuous_const (y := v))).continuousOn
    fun _ ht => ⟨ht, mem_univ _⟩

theorem pos (h : ClassicalInputs a b u) (t : ℝ) (ht : 0 ≤ t) (v : Velocity) :
    0 < u t v :=
  h.classical.choose_spec.positive h.initial b.A_pos b.α_pos h.upper t ht v

theorem mass (h : ClassicalInputs a b u) (t : ℝ) (ht : 0 ≤ t) :
    (∫ v, u t v) = 1 :=
  landau_mass_conservation b.A_pos b.α_pos h.initial.mass h.classical.choose_spec
    h.upper h.divergence (fun r hr => h.pos r hr.le) h.flux t ht

theorem profiles (a : InitialBounds) (b : LandauBounds) :
    ∃ l > (0 : ℝ), ∃ U > (0 : ℝ), ∀ u, ClassicalInputs a b u →
      ∀ t, 0 ≤ t → GaussianProfile l U (u t) := by
  have hG : 0 < max a.L₁ b.G := a.gradient_pos.trans_le (le_max_left _ _)
  obtain ⟨l, hl, U, hU, hp⟩ := profile_of_log_gradient b.A_pos b.α_pos hG
  refine ⟨l, hl, U, hU, fun u h t ht => ?_⟩
  refine hp _ (h.pos t ht) (h.mass t ht) (h.upper t ht) ?_ ?_
  · rcases ht.eq_or_lt with rfl | ht
    · exact h.initial.log_diff
    · exact ((h.space t ht).differentiable (by norm_num)).log fun v => (h.pos t ht.le v).ne'
  · intro v
    rcases ht.eq_or_lt with rfl | ht
    · exact (h.initial.gradient_bound v).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (bracket_pos v).le)
    · exact ((h.flux t ht).gradient v).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (bracket_pos v).le)

end ClassicalInputs

namespace LocalizedFlow

variable {N : ℕ} (s : LocalizedFlow N)

/-- Particle inputs after proving the integrated defect estimate. -/
structure FlowInputs (a : InitialBounds) (b : LandauBounds) : Prop where
  landau : ClassicalInputs a b s.f
  product_initial : s.F 0 = s.reference 0
  kac : IsWeakKacSolution s.F
  wellPosed : WeakKacWellPosed N
  scores : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    HasWeakRelativeScore (s.low a.L₀ t) (s.f t) (s.P t) ∧
    Integrable (dissipationDensity (s.low a.L₀ t) (absoluteScore (s.f t) (s.P t)))
  absolute : AbsoluteEntropyLaw (s.low a.L₀) (fun t => absoluteScore (s.f t) (s.P t))
  moving : AdmitsMovingTest (s.low a.L₀) (fun t => logTensor (s.f t))

theorem estimates_of_inputs (a : InitialBounds) (b : LandauBounds) :
    ∃ l > (0 : ℝ), ∃ U > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ {n : ℕ}, 0 < n → ∀ u : LocalizedFlow n, u.FlowInputs a b →
      u.Estimates a.L₀ l U C c := by
  obtain ⟨l, hl, U, hU, hp⟩ := ClassicalInputs.profiles a b
  have hL := a.gaussian_pos
  have hK := zero_lt_one.trans (energyThreshold_gt_one hL)
  obtain ⟨C, c, hC, hc, hdef⟩ := ims_defect_estimate b.G b.H (energyThreshold a.L₀) l U hK hl hU
  refine ⟨l, hl, U, hU, C, hC, c, hc, ?_⟩
  intro n hn u h
  have hf := hp u.f h.landau
  have hcore : u.Core a.L₀ l U :=
    ⟨h.product_initial, hf, ae_of_all _ h.landau.initial.gaussian, h.kac, h.wellPosed⟩
  obtain ⟨hlo, _, hs, _⟩ := hcore.branches hn hL
  have hspace := h.landau.space
  have hflux := h.landau.flux
  refine ⟨hcore, h.landau.continuous, ?_, h.absolute, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi, h.scores] with t ht hsc
    exact SpatialEntropyData.of_profile (hf t (le_of_lt ht)) hl hU (hspace t ht)
      (hflux t ht) (hlo.integrable (le_of_lt ht)) (hlo.nonneg t (le_of_lt ht))
      (hs t) hsc.1 hsc.2
  · exact h.moving.log_law (fun r hr => (hf r hr).pos)
      (fun r hr => (hspace r hr).differentiable (by norm_num))
      (fun r hr => ((hf r hr.le).meanFlux_regular hl hU (hspace r hr)
        (hflux r hr)).differentiable le_rfl) h.landau.divergence
  · intro R hR
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h.scores] with t ht hsc
    have ht' : 0 < t := ht
    exact hdef hn _ _ _ (hf t ht'.le) (hspace t ht) (hflux t ht)
      (hcore.lowPair hn hL hl hU t ht'.le) (hs t) hsc.1 hsc.2 R hR

end LocalizedFlow
end FengWangKac

namespace FengWangKac.LocalizedFlow

/-- Theorem 1.3 and Corollary 1.4 with the remaining analytical inputs
exposed in FlowInputs. The same constant works for every particle count. -/
theorem finite_rates (a : InitialBounds) (b : LandauBounds) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ u : LocalizedFlow n, u.FlowInputs a b →
      ∀ t : ℝ, 0 ≤ t →
      u.fullEntropy t ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkN : k ≤ n,
        u.marginalDistance hkN t ≤ 2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨l, hl, U, hU, C, hC, c, hc, h⟩ := estimates_of_inputs a b
  refine ⟨_, allCountConstant_pos a.L₀ hl hU C c, ?_⟩
  intro n hn u hu t ht
  have he := h hn u hu
  exact ⟨finiteTimeAll hn a.gaussian_pos hl hU hC.le hc he t ht,
    fun {_} hk hkN => finiteTimeMarginal hk hkN a.gaussian_pos hl hU hC.le hc he t ht⟩

end FengWangKac.LocalizedFlow
