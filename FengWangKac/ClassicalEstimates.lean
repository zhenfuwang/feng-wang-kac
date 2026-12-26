import FengWangKac.MovingTest
import FengWangKac.Barrier
import FengWangKac.DefectEstimate
import FengWangKac.MarginalRates

/-!
# Connecting the Landau solution to the entropy estimates

The Gaussian constants come from the barrier argument. The large-velocity
estimate and the localized entropy pair are derived at almost every time
before invoking the small-velocity bound. All constants are chosen before
the particle count, the flow, and the observation time.
-/

noncomputable section
open MeasureTheory Real Set

namespace FengWangKac

/-- Common numerical bounds for a class of classical solutions. -/
structure LandauBounds where
  C : ℝ
  c : ℝ
  D : ℝ
  rate : ℝ
  power : ℝ
  A : ℝ
  α : ℝ
  G : ℝ
  H : ℝ
  C_pos : 0 < C
  c_pos : 0 < c
  rate_pos : 0 < rate
  power_pos : 0 < power
  A_pos : 0 < A
  α_pos : 0 < α

/-- Current one-particle inputs, including both forms of the equation. -/
structure ClassicalInputs (a : InitialBounds) (b : LandauBounds)
    (u : ℝ → Velocity → ℝ) : Prop where
  initial : InitialDensity a (u 0)
  classical : ∃ σ, IsClassicalLandauSolution u σ
  coeff : LandauCoefficientBounds u b.C b.c
  local_decay : LocalMaxwellianDecay b.D b.rate b.power u
  mass : ∀ t, 0 ≤ t → (∫ v, u t v) = 1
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

theorem profiles (a : InitialBounds) (b : LandauBounds) :
    ∃ l > (0 : ℝ), ∃ U > (0 : ℝ), ∀ u, ClassicalInputs a b u →
      ∀ t, 0 ≤ t → GaussianProfile l U (u t) := by
  obtain ⟨l, hl, U, hU, hp⟩ := uniform_gaussian_profile a b.C_pos b.c_pos b.D
    b.rate_pos b.power_pos b.A_pos b.α_pos
  refine ⟨l, hl, U, hU, fun u h => ?_⟩
  exact hp u _ h.initial h.classical.choose_spec h.coeff h.local_decay h.mass h.upper

end ClassicalInputs

namespace LocalizedFlow

variable {N : ℕ} (s : LocalizedFlow N)

/-- Remaining particle inputs. Only the truncated flux at radii at least
one occurs in the last field. -/
structure FlowInputs (a : InitialBounds) (b : LandauBounds) (A : ℝ) : Prop where
  landau : ClassicalInputs a b s.f
  product_initial : s.F 0 = s.reference 0
  kac : IsWeakKacSolution s.F
  wellPosed : WeakKacWellPosed N
  scores : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    HasWeakRelativeScore (s.low a.L₀ t) (s.f t) (s.P t) ∧
    Integrable (dissipationDensity (s.low a.L₀ t) (absoluteScore (s.f t) (s.P t)))
  absolute : AbsoluteEntropyLaw (s.low a.L₀) (fun t => absoluteScore (s.f t) (s.P t))
  moving : AdmitsMovingTest (s.low a.L₀) (fun t => logTensor (s.f t))
  small : ∀ R : ℝ, 1 ≤ R → ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
    integratedFluxDefect (s.low a.L₀ t) (s.P t) (smallFlux (s.f t) R)
      (smallMeanFlux (s.f t) R) ≤
      (1 / 2 : ℝ) * s.loss a.L₀ t + A * R * (s.lowEntropy a.L₀ t + 1 / N)

theorem estimates_of_inputs (a : InitialBounds) (b : LandauBounds) {A : ℝ} (hA : 0 ≤ A) :
    ∃ l > (0 : ℝ), ∃ U > (0 : ℝ), ∃ C > (0 : ℝ), ∃ c > (0 : ℝ),
    ∀ {n : ℕ}, 0 < n → ∀ u : LocalizedFlow n, u.FlowInputs a b A →
      u.Estimates a.L₀ l U C c := by
  obtain ⟨l, hl, U, hU, hp⟩ := ClassicalInputs.profiles a b
  have hL := a.gaussian_pos
  have hK := zero_le_one.trans (energyThreshold_gt_one hL).le
  obtain ⟨C, c, hC, hc, hdef⟩ := defect_estimate b.G b.H (energyThreshold a.L₀) l U A hK hl hU hA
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
    have hsmall : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 1 ≤ R →
        integratedFluxDefect (u.low a.L₀ t) (u.P t) (smallFlux (u.f t) R)
          (smallMeanFlux (u.f t) R) ≤ (1 / 2 : ℝ) * u.loss a.L₀ t +
          A * R * (u.lowEntropy a.L₀ t + 1 / n) := by
      by_cases hr : 1 ≤ R
      · exact (h.small R hr).mono fun t ht _ => ht
      · exact ae_of_all _ fun _ h' => (hr h').elim
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h.scores, hsmall] with t ht hsc hsm
    have ht' : 0 < t := ht
    have hg := hf t ht'.le
    exact hdef hn _ _ _ hg (hspace t ht).continuous (contDiff_logGradient hg.pos (hspace t ht))
      (hflux t ht) (hcore.lowPair hn hL hl hU t ht'.le) (hs t) hsc.1 hsc.2 R hR hsm

end LocalizedFlow
end FengWangKac

namespace FengWangKac.LocalizedFlow

/-- Theorem 1.3 and Corollary 1.4 with the remaining analytical inputs
exposed in FlowInputs. The same constant works for every particle count. -/
theorem finite_rates (a : InitialBounds) (b : LandauBounds) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K > (0 : ℝ), ∀ {n : ℕ}, 0 < n → ∀ u : LocalizedFlow n, u.FlowInputs a b A →
      ∀ t : ℝ, 0 ≤ t →
      u.fullEntropy t ≤ K / n * exp (K * t * √(log n)) ∧
      ∀ {k : ℕ}, 0 < k → ∀ hkN : k ≤ n,
        u.marginalDistance hkN t ≤ 2 * √K * √((k : ℝ) / n) * exp (K * t * √(log n) / 2) := by
  obtain ⟨l, hl, U, hU, C, hC, c, hc, h⟩ := estimates_of_inputs a b hA
  refine ⟨_, allCountConstant_pos a.L₀ hl hU C c, ?_⟩
  intro n hn u hu t ht
  have he := h hn u hu
  exact ⟨finiteTimeAll hn a.gaussian_pos hl hU hC.le hc he t ht,
    fun {_} hk hkN => finiteTimeMarginal hk hkN a.gaussian_pos hl hU hC.le hc he t ht⟩

end FengWangKac.LocalizedFlow
