import FengWangKac.BoltzmannFarDecayGear

/-! # Localization from the critical cap bound at twice the observation radius -/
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
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}

theorem Gear.position
    (hw : Gear n κ ν₀ α N H C G c₀ B Y d ε R K J L Q Z₁ r)
    (hf : Density f) (hr : 0 < r)
    (hs : sample (CapMass.cap r) f x ≤ remoteSize B R κ*r^κ)
    (hz : ε*r^κ ≤ focused n (Q*r) r y f x) : ‖x-y‖ ≤ Q*(R*r) := by
  have hq := zero_lt_one.trans_le hw.geometry.wide
  have hR := zero_lt_one.trans_le hw.geometry.radius
  by_contra! h
  have hh := mul_le_mul (shade_tail hr hq hR h.le n) hs
    (CapMass.cap_nonneg hf _ _) (by positivity)
  have ht := hz.trans hh
  rw [← mul_assoc] at ht
  exact hw.locate.not_ge (le_of_mul_le_mul_right ht (Real.rpow_pos_of_pos hr _))

theorem Gear.control (hw : Gear n κ ν₀ α N H C G c₀ B Y d ε R K J L Q Z₁ r) (hr : 0 < r) :
    16*L*r ≤ 1 ∧ Q*(R*r) ≤ 1 := by
  have h := hw.short.trans (by norm_num : (1:ℝ)/5 ≤ 1)
  have hq := zero_le_one.trans hw.geometry.wide
  exact ⟨(mul_le_mul_of_nonneg_right hw.geometry.shift hr.le).trans
    ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le hw.geometry.radius) hq).trans h),h⟩

theorem Gear.caps (hw : Gear n κ ν₀ α N H C G c₀ B Y d ε R K J L Q Z₁ r) (hf : Density f)
    (hr : 0 < r) (hp : CapMass.Growth f (2*r) B κ) (z : Velocity) :
    sample (CapMass.cap (R*r)) f z ≤ remoteSize B R κ*r^κ := by
  have hR := zero_lt_one.trans_le hw.geometry.radius
  have ha := mul_le_mul_of_nonneg_right hw.strict hr.le
  have hu := (le_mul_of_one_le_left (mul_pos hR hr).le hw.geometry.wide).trans (hw.control hr).2
  have h := (CapMass.sample_peak hf (mul_pos hR hr) z).trans (hp _ (mul_pos hR hr) ha hu)
  rwa [Real.mul_rpow hR.le hr.le,← mul_assoc] at h

theorem Gear.small (hw : Gear n κ ν₀ α N H C G c₀ B Y d ε R K J L Q Z₁ r) (hf : Density f)
    (hr : 0 < r) (hp : CapMass.Growth f (2*r) B κ) (z : Velocity) :
    sample (CapMass.cap r) f z ≤ remoteSize B R κ*r^κ :=
  (CapMass.sample_mono hf hr (le_mul_of_one_le_left hr.le hw.geometry.radius) z).trans
    (hw.caps hf hr hp z)

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
