import FengWangKac.BoltzmannHSUadBounds

/-! # The interaction contribution to the second time derivative of entropy -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}



def driverDiff (h f q : Velocity → ℝ) (x : Event) :=
  driver h q f x + driver h f q x

theorem driver_hasDerivAt (hu : ∀ v, HasDerivAt (fun r => u r v) (q v) t)
    (h : Velocity → ℝ) (x : Event) :
    HasDerivAt (fun r => driver h (u r) (u r) x) (driverDiff h (u t) q x) t := by
  have hd := ((hu (before x).1).mul (hu (before x).2)).mul_const (jumpAt (logDensity h) x)
  rw [add_mul] at hd
  exact hd

theorem driver_integral (W : Rate) (h q f : Velocity → ℝ)
    (hi : Integrable (driver h q f) W.law) (hj : Integrable (driver h f q) W.law) :
    1/2 * (∫ x, driverDiff h f q x ∂W.law) = ∫ x, driver h q f x ∂W.law := by
  have he := W.exchange_preserving.integral_comp' (driver h q f)
  simp only [driver_exchange] at he
  simp only [driverDiff]
  rw [integral_add hi hj,he]
  ring

def interaction (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (g : Velocity → ℝ) (δ t : ℝ) :=
  ∫ x, driver (regularize u g δ t) (velocity b γ u t) (u t) x ∂(full b γ).law

namespace Motion
variable (H : Motion b γ u g T δ K R)
include H

theorem driver_deriv (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r =>
      ∫ x, driver (regularize u g δ t) (u r) (u r) x ∂(full b γ).law)
      (∫ x, driverDiff (regularize u g δ t) (u t) (velocity b γ u t) x ∂(full b γ).law) t := by
  let h := regularize u g δ t
  let W := full b γ
  have hq (r) (hr : r ∈ Ioo 0 T) (v) : ‖velocity b γ u r v‖ ≤ K/δ*h v :=
    (H.speed r hr v).trans (H.margin ht v)
  have hf (r) (hr : r ∈ Ioo 0 T) (v) : ‖u r v‖ ≤ K/δ*h v :=
    (H.state hr v).trans (H.margin ht v)
  have hh : Measurable h := H.meas' ht
  have hd : PositiveDensity h := H.positive' ht
  have h₁ := driver_int hh hd (H.charge t ht) (H.meas ht) (H.meas ht) (hf t ht) (hf t ht)
  have h₂ := unit_expected hh hd (H.charge t ht)
  let M := K/δ*(K/δ)
  have h₃ := (h₂.integrable.const_mul M).add (h₂.integrable.const_mul M)
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r => driver h (u r) (u r))
    (F' := fun r => driverDiff h (u r) (velocity b γ u r))
    (μ := W.law) hε ?_ h₁ ?_ ?_ h₃ ?_).2
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    exact (driver_meas hh (H.meas hr) (H.meas hr)).aestronglyMeasurable
  · exact ((driver_meas hh (H.velocity_meas ht) (H.meas ht)).add
      (driver_meas hh (H.meas ht) (H.velocity_meas ht))).aestronglyMeasurable
  · filter_upwards with x r hr
    exact (norm_add_le _ _).trans (add_le_add
      (driver_bound hd (hq r (he hr)) (hf r (he hr)) x)
      (driver_bound hd (hf r (he hr)) (hq r (he hr)) x))
  filter_upwards with x r hr
  exact driver_hasDerivAt (H.equation r (he hr)) h x

theorem pairing_deriv (ht : t ∈ Ioo 0 T) :
    HasDerivAt (pairing b γ u g δ t) (interaction b γ u g δ t) t := by
  have hq (v) := (H.speed t ht v).trans (H.margin ht v)
  have hh := H.meas' ht
  have hd := H.positive' ht
  have h₁ := driver_int hh hd (H.charge t ht) (H.velocity_meas ht) (H.meas ht) hq (H.matched ht)
  have h₂ := driver_int hh hd (H.charge t ht) (H.meas ht) (H.velocity_meas ht) (H.matched ht) hq
  have he := (H.driver_deriv ht).const_mul (1/2:ℝ)
  rw [driver_integral _ _ _ _ h₁ h₂] at he
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
  exact H.pairing_eq ht hr

theorem interaction_bound (ht : t ∈ Ioo 0 T) :
    ‖interaction b γ u g δ t‖ ≤ 2 * √(1 + timeEnergy b γ u g δ t) * R :=
  driver_score (H.meas' ht) (H.positive' ht) (H.charge t ht)
    (H.velocity_meas ht) (H.rate_int ht) (H.matched ht)

end Motion

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
