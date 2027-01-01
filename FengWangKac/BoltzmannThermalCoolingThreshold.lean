import FengWangKac.BoltzmannThermalCoolingInverse

/-! # Common threshold and moment order for instantaneous damping -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling
open ThermalTail
open HighTail (index index_mem)
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}

theorem threshold (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hp : 3 < P*(3+γ+ν₀)) (hq : P*(3+γ) < 3)
    (hk : 0 < k₀) (hk' : 3*k₀ < P) (hw : exponent γ P < ν₀*k₀) :
    ∃ n : ℕ, ∀ X ≥ (1:ℝ), ∀ B > (0:ℝ), ∃ M > (0:ℝ),
      ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, LogSlice f c C a A L →
        Decay f P X → Expected volume (Relaxation.weight n f) B →
        Expected volume (Relaxation.weight 2 f) B →
        ∀ v, (∀ w, f w ≤ f v) → M ≤ f v →
          softQ b γ f v ≤ -(f v)^(1+ν₀*k₀) := by
  obtain ⟨_,h⟩ := ThermalTail.range hγ hb hc hp hq
  obtain ⟨α,ha,i,hi,hi'⟩ := slack h.high hk hk'
  obtain ⟨j,hj⟩ := band hb.exponent.1
  obtain ⟨K,hK⟩ := prices γ P (Morrey.price γ+2) h.below
  let n := j*3*(i+1)
  refine ⟨n,fun X hX B hB => ?_⟩
  obtain ⟨R,U₁,hr⟩ := cuts B (cube P X)
  obtain ⟨U,hu,hu'⟩ := hj R _ (drain_pos hr.radius hb.lower_pos ν₀)
  have h₁ := powers hi' one_pos (64*R*U^3*factor n B X)
  have h₂ := powers hw zero_lt_two (4*b.betaTwo*K*X^(index γ))
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((h₁.and h₂).and (eventually_ge_atTop 1))
  refine ⟨M,zero_lt_one.trans_le (hM M le_rfl).2,?_⟩
  intro c C a A L f hf hd hm h₂' v hmax hv
  obtain ⟨⟨he,hl⟩,hv'⟩ := hM _ hv
  exact drift hγ hb hu hr.radius h.high hk rfl ha hi hX hB.le hf hd hm hv'
    he.le hK hl.le hr hu' h₂' (cubic (density hf) h.high hd (one_pos.trans_le hX)) hmax

end BalanceTail.Cooling
end FengWangKac.Boltzmann.Continuation.Viscosity
