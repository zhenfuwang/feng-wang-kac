import FengWangKac.BoltzmannCriticalBandGrowth

/-! # Time and geometric separation for growing velocities -/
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

variable {w₀ : Indices γ₁ ν₀}

theorem Margin.attenuation (h : Margin w₀ κ μ θ) (hd : 0 < d) (hδ : 0 < δ) (hp : 0 < P) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), exp (-(d*ρ^(3*θ)/2*(ρ^(-w₀.k))^(-ν₀)*(δ*ρ^μ)*(ρ^(-1:ℝ))^ν₀)) *
      remoteSize (P*ρ^(-μ)) (ρ^(-1:ℝ)) κ ≤ ρ^w₀.m := by
  have ht := exponential_small (sub_pos.mpr h.time)
    (show 0 < d/2*δ by positivity) (w₀.m+(μ+κ))
  filter_upwards [self_mem_nhdsWithin,ht _ (inv_pos.mpr hp)] with ρ hr hh'
  have hh := mem_Ioi.mp hr
  have he : d*ρ^(3*θ)/2*(ρ^(-w₀.k))^(-ν₀)*(δ*ρ^μ)*(ρ^(-1:ℝ))^ν₀ =
      d/2*δ*ρ^(-(ν₀-(w₀.k*ν₀+μ+3*θ))) := by
    rw [← Real.rpow_mul hh.le,← Real.rpow_mul hh.le,neg_mul_neg,neg_one_mul,
      show -(ν₀-(w₀.k*ν₀+μ+3*θ)) = (w₀.k*ν₀+μ+3*θ) + -ν₀ by ring,
      Real.rpow_add hh (w₀.k*ν₀+μ+3*θ),
      Real.rpow_add hh (w₀.k*ν₀+μ),Real.rpow_add hh (w₀.k*ν₀)]
    ring
  rw [he,remoteSize,← Real.rpow_mul hh.le,neg_one_mul,mul_assoc P,
    ← Real.rpow_add hh,← neg_add]
  refine (mul_le_mul_of_nonneg_right hh' (by positivity : 0 ≤ P*ρ^(-(μ+κ)))).trans_eq ?_
  rw [Real.rpow_add hh,Real.rpow_neg hh.le]
  field_simp

theorem Margin.geometry (h : Margin w₀ κ μ θ) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Geometry (3*ρ^(-θ)) (ρ^(-1:ℝ)) (ρ^(-w₀.k)) (ρ^(-w₀.j))
      (ρ^(-w₀.ℓ)) (ρ^(-w₀.q)) := by
  have h₁ := (((Power.const 64).mul ((Power.const 3).mul (Power.base (-θ)))).mul
    (Power.base (-w₀.k))).small (δ := -1) (by linarith only [h.enlarge])
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,h₁.unit,w₀.geometry (le_refl 1)] with ρ hr ha hg
  have hρ : 1 ≤ ρ^(-θ) := (Real.rpow_zero ρ).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (neg_nonpos.mpr h.growth.le))
  exact ⟨by linarith,hg.band,ha,hg.window,hg.spread,hg.shift⟩

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
