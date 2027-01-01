import FengWangKac.BoltzmannCriticalBandAttenuation

/-! # Joint choice of the aperture, localization width and waiting time -/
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

theorem Loss.tune (h : Loss w₀ κ μ) (hY : 1 ≤ Y) (hd : 0 < d)
    (hδ : 0 < δ) (hp : 0 < P) (hε : 0 < ε₀) (N H C G c₀ : ℝ) :
    ∃ ρ ∈ Ioo (0:ℝ) 1, ∃ ε ≤ ε₀, ∃ K A L, Parameters w₀.n κ ν₀ N H C G c₀
      (P*ρ^(-μ)) Y (δ*ρ^μ) d ε (ρ^(-1:ℝ)) K A L (ρ^(-w₀.q)) := by
  obtain ⟨ρ,hr,hg,he,hl,ha,hu⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT zero_lt_one)).and
    ((w₀.geometry hY).and ((h.error_le N H C G c₀ P hd).and ((h.localize P).and
      ((h.attenuation hd hδ hp).and (LocalMass.small_cost w₀.scale hε 1)))))).exists
  rw [one_mul] at hu
  refine ⟨ρ,hr,_,hu,_,_,_,hg,?_,Real.rpow_pos_of_pos hr.1 _,he,hl,ha⟩
  rw [Real.rpow_neg hr.1.le,Real.rpow_one]
  exact (one_lt_inv₀ hr.1).mpr hr.2

structure LocalBounds (κ ν₀ γ G H M B τ B₀ P δ Q R α : ℝ) : Prop where
  power : 0 < α
  positive : 0 < δ
  duration : δ ≤ τ
  mass : M ≤ P
  slow : Kato.fee γ ν₀ G H P * δ ≤ 1/2
  spatial : (2:ℝ)^κ * (B₀*(1+B)) + factor κ M α*(Q*R)^α ≤ P

theorem rescale_fee (hρ : 0 < ρ) (μ γ ν₀ G H P δ : ℝ) :
    Kato.fee γ ν₀ G H (P*ρ^(-μ)) * (δ*ρ^μ) = Kato.fee γ ν₀ G H P * δ := by
  rw [Real.rpow_neg hρ.le]
  unfold Kato.fee
  field_simp

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
