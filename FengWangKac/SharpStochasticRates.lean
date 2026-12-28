import FengWangKac.SharpSmoothStochastic
import FengWangKac.SharpSobolevFullRate
import FengWangKac.SharpLawPowers

/-! # Power estimates and stochastic rates for initial laws with weak log derivatives -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

open KacProcess

/-- The original and smoothed systems solve the Brownian equation for all times.
The estimates use the same reference flow and constants depending only on the
initial bounds and the time horizon. The two systems need not share noises. -/
theorem stochastic_rates_from_law (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) :
    ∃ C p M : ℝ → ℝ, (∀ T, 0 ≤ T → 0 < C T ∧ p T ∈ Ioo (1:ℝ) 2 ∧ 0 < M T) ∧
    ∀ {f : Velocity → ℝ}, SobolevLaw L J K f →
      ∃ (u : ℝ → Velocity → ℝ) (hp : PositiveDensity (u 0)),
        u 0 =ᵐ[volume] f ∧ SobolevFlow (u 0) u ∧
        (∀ T, 0 ≤ T → AllPowers u T (p T) (M T)) ∧
        ∀ {n : ℕ}, 0 < n →
          (∃ F : ℝ → Configuration n → ℝ, IsWeakKacSolution F ∧
            F 0 =ᵐ[volume] tensorDensity f ∧ UniqueWeakKacFrom F ∧ StochasticLaw hp F ∧
            ∀ T, 0 ≤ T → FiniteRate (C T) T u F ∧ LocalRates (C T) T F u) ∧
          ∀ h : ℝ, 0 < h → h ≤ 1 →
            ∃ (hq : PositiveDensity (smooth h (u 0))) (P : ℝ → Configuration n → ℝ),
              IsWeakKacSolution P ∧ P 0 = tensorDensity (smooth h (u 0)) ∧
              UniqueWeakKacFrom P ∧ EnergyLocallyBounded P ∧ StochasticLaw hq P := by
  obtain ⟨C,hC,hr⟩ := rates_from_law hL hJ hK
  choose p hp M hM h using fun T : ℝ => powers_of_sobolev hL hJ hK (le_max_left 0 T)
  refine ⟨C,p,M,fun T ht => ⟨hC T ht,hp T,hM T⟩,?_⟩
  intro f hi
  obtain ⟨u,he,hu,hv⟩ := hr hi
  have hd := hu.initial_data hi he hJ.le
  refine ⟨u,⟨hd.pos,hd.mass⟩,he,hu,?_,?_⟩
  · intro T ht n hn
    simpa only [max_eq_right ht] using (h T u hd hu).1 (N := n) hn
  intro n hn
  obtain ⟨⟨F,hF,h₀,hU⟩,ha⟩ := hv hn
  exact ⟨⟨F,hF,h₀,hU,hd.stochastic hL he hn hF h₀,ha F hF h₀⟩,
    fun _ => hu.smoothed_stochastic hd hL hJ hK hn⟩

end FengWangKac.Sharp
