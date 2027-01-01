import FengWangKac.BoltzmannUniformDataLocal

/-! # Uniform high peak damping on a kinetic interval -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling.UniformData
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
variable {γ₂ γ₃ I₀ J₀ J₁ M₂ c₃ d₆ : ℝ} {j₁ m₃ i₀ i₁ : ℕ}
open Neighborhood (power_mono prices_common rate_uniform)

theorem high (h₀ : VerySoft γ₀) (h₂ : VerySoft γ₂) (hle : γ₀ ≤ γ₂)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hc : γ₀+ν₀ < -2)
    (hp : 3 < P*(3+γ₀+ν₀)) (hq : P*(3+γ₂) < 3)
    (hk : 0 < k₀) (hk' : 3*k₀ < P) (hw : exponent γ₀ P < ν₀*k₀) :
    ∃ n : ℕ, ∀ X ≥ (1:ℝ), ∀ B > (0:ℝ), ∃ M > (0:ℝ),
      ∀ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, γ ∈ Icc γ₀ γ₂ → LogSlice f c C a A L →
        Decay f P X → Expected volume (Relaxation.weight n f) B →
        Expected volume (Relaxation.weight 2 f) B →
        ∀ v, (∀ w, f w ≤ f v) → M ≤ f v →
          softQ b γ f v ≤ -(f v)^(1+ν₀*k₀) := by
  have hP : 0 < P := pos_of_mul_pos_left (by linarith only [hp] : 0 < P*(3+γ₀+ν₀))
    (by linarith only [h₀.1,hb.exponent.1])
  have hq₀ : P*(3+γ₀) < 3 :=
    (mul_le_mul_of_nonneg_left (by linarith only [hle]) hP.le).trans_lt hq
  obtain ⟨_,h⟩ := ThermalTail.range h₀ hb hc hp hq₀
  obtain ⟨α,ha,i,hi,hi'⟩ := slack h.high hk hk'
  obtain ⟨j,hj⟩ := band hb.exponent.1
  have hh : 0 < exponent γ₂ P := by unfold exponent index; linarith only [hq]
  obtain ⟨K,hK,hk₁⟩ := prices_common h₀ h.high hh
  let n := j*3*(i+1)
  refine ⟨n,fun X hX B hB => ?_⟩
  obtain ⟨R,U₁,hr⟩ := cuts B (cube P X)
  obtain ⟨U,hu,hu'⟩ := hj R _ (drain_pos hr.radius hb.lower_pos ν₀)
  have h₁ := powers hi' one_pos (64*R*U^3*factor n B X)
  have hforce := powers hw zero_lt_two (4*b.betaTwo*(K*X)*X^(index γ₀))
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((h₁.and hforce).and (eventually_ge_atTop 1))
  refine ⟨M,zero_lt_one.trans_le (hM M le_rfl).2,?_⟩
  intro γ c C a A L f hγ' hf hd hm h₂' v hmax hv
  obtain ⟨⟨he,hl⟩,hv'⟩ := hM _ hv
  have hγ : VerySoft γ := ⟨h₀.1.trans_le hγ'.1,hγ'.2.trans h₂.2⟩
  have h₃ := mul_le_mul_of_nonneg_left (rate_uniform h₀ hγ hγ'.1 hP hK hX hv')
    (mul_pos (by norm_num : (0:ℝ)<4) b.second_pos).le
  unfold rate at h₃
  exact drift hγ hb hu hr.radius h.high hk rfl ha hi hX hB.le hf hd hm hv'
    he.le (hk₁ γ hγ' hγ) (by linarith only [hl,h₃]) hr hu' h₂' (cubic (density hf) h.high hd (one_pos.trans_le hX)) hmax

end BalanceTail.Cooling.UniformData
end FengWangKac.Boltzmann.Continuation.Viscosity
