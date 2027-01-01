import FengWangKac.BoltzmannArrivalTail

/-! # Forward smallness of excess mass above each inverse radius -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace Arrival
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}
open Superlevel
variable {r d₁ d₂ L₀ T₀ N₀ X₂ Z₂ A₃ : ℝ}

theorem forward (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) (hc : 0 < c) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) d, ∀ t ≥ s, t-s ≤ H*r^A →
      tail (c/r) (u t) ≤ ε*r^2 := by
  obtain ⟨z,hz,hc',hw⟩ := threshold hH hc ha (speed_pos b γ f)
  obtain ⟨d,hd,h⟩ := cubic_tail (hl.density _ hs) (hl.cubic hs).integrable hz (half_pos hε)
  refine ⟨d,hd,fun r hr t ht hτ => ?_⟩
  have h₀ := hr.1
  have hu : speedFactor b γ f * (z/r)^(-2-γ) * (t-s) ≤ 1 := by
    have h₁ := speed_pos b γ f
    refine (mul_le_mul_of_nonneg_left hτ (by positivity :
      0 ≤ speedFactor b γ f * (z/r)^(-2-γ))).trans ?_
    rw [show -2-γ = A by linarith,Real.div_rpow hz.le h₀.le]
    have hp : 0 < r^A := by positivity
    exact (show speedFactor b γ f * (z^A/r^A) * (H*r^A) =
      speedFactor b γ f * z^A * H by field_simp).trans_le hw
  have hh := Superlevel.window hl hs ht (div_pos hz h₀) hu
  have hi : 2*(z/r) ≤ c/r := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc' h₀.le
  refine (tail_mono (hl.density _ (hs.trans ht)) (by positivity) hi).trans (hh.trans ?_)
  linarith only [h r hr]

theorem average_tail (hf : Density f) (hr : 0 < r) (hM : 0 < M) (w : Velocity) :
    Backward.average f w r ≤ M*(r^3 * Packets.radialMass 0) + tail M f := by
  have hh : Expected volume (Superlevel.excess M f) (tail M f) :=
    ⟨excess_int hf hM.le,le_rfl⟩
  have he := ((Backward.volume_estimate hr w).scale hM.le).add hh
  refine (integral_mono (Backward.average_int hr hf.integrable w) he.integrable ?_).trans he.le
  intro v
  have hp := (Backward.probe_pos w r v).le
  have hx : f v ≤ M + Superlevel.excess M f v := by
    linarith only [show f v-M ≤ Superlevel.excess M f v from le_max_left ..]
  refine (mul_le_mul_of_nonneg_left hx hp).trans ?_
  rw [mul_add,mul_comm _ M]
  exact add_le_add le_rfl (mul_le_of_le_one_left (excess_nn _ _ _) (Backward.probe_le hr w v))

end Arrival
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
