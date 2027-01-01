import FengWangKac.BoltzmannFarDecayGear

/-! # An angular lookback long enough to absorb every polynomial entry cost -/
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
namespace AngularWindow
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}


variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}
variable {w₀ : Tuning κ ν₀} {D₁ η₁ ℓ₁ σ₃ ρ₄ ρ₅ : ℝ}

def delay (c₀ l ν₀ D₁ Y K R : ℝ) :=
  rate c₀ l ν₀ Y/2 * K^(-ν₀) * (D₁/2 * R^ν₀)

theorem waiting (w₀ : Tuning κ ν₀) (h : 3 < (w₀.b-w₀.k)*ν₀)
    (hc : 0 < c₀) (hl : 0 < l) (hD : 0 < D₁) (hB : 0 < B) :
    ∀ᶠ Y in atTop, exp (-(delay c₀ l ν₀ D₁ Y (Y^w₀.k) (Y^w₀.b))) *
      remoteSize B (Y^w₀.b) κ ≤ Y^(-w₀.s) := by
  let δ := (w₀.b-w₀.k)*ν₀-3
  have hδ : 0 < δ := sub_pos.mpr h
  let C := c₀/8^3*negative l ν₀/2*(D₁/2)
  have hn := negative_pos hl ν₀
  have hC : 0 < C := by unfold C; positivity
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    ((w₀.b*κ+w₀.s)/δ) C hC).comp (tendsto_rpow_atTop hδ)
  filter_upwards [eventually_gt_atTop (0:ℝ),he.eventually (ge_mem_nhds
    (show (0:ℝ) < 1/B by positivity))] with Y hy ht
  have hh : delay c₀ l ν₀ D₁ Y (Y^w₀.k) (Y^w₀.b) = C*Y^δ := by
    unfold delay rate C
    rw [← Real.rpow_mul hy.le,← Real.rpow_mul hy.le,
      show δ = -3 + w₀.k*(-ν₀) + w₀.b*ν₀ by unfold δ; ring,
      Real.rpow_add hy,Real.rpow_add hy,Real.rpow_neg hy.le,Real.rpow_ofNat]
    ring
  change (Y^δ)^((w₀.b*κ+w₀.s)/δ) * exp (-C*Y^δ) ≤ 1/B at ht
  rw [← Real.rpow_mul hy.le,mul_div_cancel₀ _ hδ.ne',neg_mul,le_div_iff₀ hB,
    Real.rpow_add hy] at ht
  unfold remoteSize
  rw [hh,← Real.rpow_mul hy.le,Real.rpow_neg hy.le,← one_div,le_div_iff₀ (by positivity)]
  linarith only [ht]

end AngularWindow
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
