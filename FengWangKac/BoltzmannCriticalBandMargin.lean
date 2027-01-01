import FengWangKac.BoltzmannCriticalBandPolynomial

/-! # Choosing the velocity growth rate after fixing the cost of high pressure -/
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

structure Margin (w : Indices γ₁ ν₀) (κ μ θ : ℝ) : Prop where
  positive : 0 < μ
  growth : 0 < θ
  space : κ + 2*μ + 3*θ < γ₁
  time : w.k*ν₀ + μ + 3*θ < ν₀
  enlarge : w.k+θ < 1

variable {w₀ : Indices γ₁ ν₀}

theorem Margin.loss (h : Margin w₀ κ μ θ) : Loss w₀ κ μ :=
  ⟨h.positive,by linarith [h.space,h.growth],by linarith [h.time,h.growth]⟩

theorem margin (h : Loss w₀ κ μ) (hη : 0 < η) (hj : 0 < j) :
    ∃ θ, Margin w₀ κ μ θ ∧ 3*θ*j < μ/η ∧ 3*θ*j < w₀.m := by
  have h₁ := sub_pos.mpr h.space
  have h₂ := sub_pos.mpr h.time
  have h₃ := sub_pos.mpr w₀.band.2
  have h₄ := div_pos h.positive hη
  have h₅ := w₀.scale
  have h₆ : 0 < 3*j := by positivity
  obtain ⟨θ,hθ,h'⟩ := exists_between (show 0 < min ((γ₁-(κ+2*μ))/3)
      (min ((ν₀-(w₀.k*ν₀+μ))/3) (min (1-w₀.k) (min (μ/η/(3*j)) (w₀.m/(3*j))))) from
    lt_min (by positivity) (lt_min (by positivity) (lt_min h₃
      (lt_min (div_pos h₄ h₆) (div_pos h₅ h₆)))))
  simp only [lt_min_iff] at h'
  rcases h' with ⟨ha,hb,hc,hd,he⟩
  exact ⟨θ,⟨h.positive,hθ,by linarith,by linarith,by linarith⟩,
    by linarith only [(lt_div_iff₀ h₆).mp hd],by linarith only [(lt_div_iff₀ h₆).mp he]⟩

theorem rate_scale (hr : 0 < ρ) (θ c₀ l ν₀ : ℝ) :
    rate c₀ l ν₀ (3*ρ^(-θ)) = rate c₀ l ν₀ 3 * ρ^(3*θ) := by
  rw [rate,rate,Real.rpow_neg hr.le,mul_comm (3:ℝ) θ,
    ← Nat.cast_ofNat (n := 3) (R := ℝ),Real.rpow_mul_natCast hr.le]
  field_simp

end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
