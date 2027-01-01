import FengWangKac.BoltzmannCriticalBandEvolution

/-! # The pressure at a single point controls a peak from below -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior

theorem exterior (hf : Density f) (hk : 0 < κ) (hr : 0 < r) (ha : r ≤ a) (x : Velocity) :
    Expected volume (CapMass.outer f x κ a) (pressure f r κ x) := by
  have hp : Expected volume (Interior.cut f x κ r) (pressure f r κ x) :=
    ⟨cut_int hf hk hr x,le_rfl⟩
  refine hp.mono ((Interior.kernel_meas hf x κ).indicator measurableSet_closedBall.compl)
    (CapMass.outer_nonneg hf x κ a) ?_
  intro v
  by_cases hv : v ∈ closedBall x a
  · rw [CapMass.outer,indicator_of_notMem (notMem_compl_iff.mpr hv)]
    exact cut_nn hf _ _ _ _
  rw [CapMass.outer,indicator_of_mem (mem_compl hv),Interior.kernel,Interior.cut]
  rw [mem_closedBall,dist_eq_norm] at hv
  rw [max_eq_right (ha.trans (le_of_not_ge hv))]

theorem sample_pressure (hf : Density f) (hk : 0 < κ) (hr : 0 < r) (x : Velocity) :
    sample (CapMass.cap r) f x ≤ pressure f r κ x*r^κ := by
  refine (CapMass.sample_ball hf hr x).trans ?_
  rw [pressure_eq hf hk hr,add_mul,mul_assoc,← Real.rpow_add hr,neg_add_cancel,
    Real.rpow_zero,mul_one]
  exact le_add_of_nonneg_right (mul_nonneg (integral_nonneg
    (CapMass.outer_nonneg hf _ _ _)) (by positivity))

theorem lower (hγ : VerySoft γ) (hg : Charges b ν₀ G) (hν : ν₀ < 1)
    (hf : Density f) (hk : 0 < κ) (he : κ = -(γ+ν₀)) (h₀ : Tilt n H)
    (hr : 0 < r) (ha : r ≤ a) (hx : Peak n a r y f x)
    (hi : Integrable (CapMass.test f x r) (full b γ).law) :
    r^ν₀ * -CapMass.motion b γ f x r ≤
      Kato.fee γ ν₀ G H 1 * pressure f r κ x * sample (CapMass.cap r) f x := by
  obtain ⟨z,hz⟩ := hx.local_peak hf hr ha
  refine (h₀.lower hi hf hg hγ hν hr hz he (exterior hf hk hr
    (by linarith : r ≤ 4*r) x) (sample_pressure hf hk hr x)).trans_eq ?_
  unfold Kato.fee
  ring

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
