import FengWangKac.BoltzmannUniformCrossingSlice
import FengWangKac.BoltzmannWeightedCapEndpoint
import FengWangKac.BoltzmannHSEzGrowth

/-! # Kinetic interpolation with a bounded constant up to the critical line -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace UniformCrossing
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}

open Nested.Endpoint.Polynomial

theorem loss_split (hγ : VerySoft γ) (hf : PositiveDensity f)
    (hc : Continuous f) (hm : ∀ w, f w ≤ M) (hr : 0 < r)
    (hσ : 0 ≤ σ) (hs : γ+(2+ν₀) = -σ)
    (hp : Expected volume (potential 0 f v (2+ν₀)) J) :
    loss γ f v ≤ M*r^γ * (r^3 * Morrey.price γ) + r^(-σ)*J := by
  have hM := (hf.pos v).trans_le (hm _)
  have h₁ := (Morrey.scaled_price hγ hr).scale (by positivity : 0 ≤ M*r^γ)
  have h₂ : Expected volume (fun z => potential 0 f v (2+ν₀) (v-z)) J :=
    ⟨(integrable_comp_sub_left _ v).mpr hp.integrable,
      by rw [integral_sub_left_eq_self]; exact hp.le⟩
  have h₃ := h₁.add (h₂.scale (by positivity : 0 ≤ r^(-σ)))
  refine (spinLaw_expected γ 0 (hc.measurable.comp (measurable_const.sub measurable_id))
    (powerLaw_expected.mpr (h₃.mono (by fun_prop)
      (fun z => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hf.pos _).le)
      (fun z => ?_)))).le
  simp only [Nested.Endpoint.Polynomial.potential,Function.comp_apply,id_eq,pow_zero,one_mul,sub_right_comm v z v,sub_self,zero_sub,norm_neg]
  have hf' := hf.pos (v-z)
  rcases lt_or_ge ‖z‖ r with h|h
  · exact le_add_of_le_of_nonneg (Morrey.local_loss hr (hm _) h γ) (by positivity)
  refine le_add_of_nonneg_of_le
    (mul_nonneg (by positivity) (localPower_nonneg _ _)) ?_
  have hz := hr.trans_le h
  rw [show γ = -σ + -(2+ν₀) by linarith only [hs],Real.rpow_add hz,mul_assoc,
    mul_comm (‖z‖^(-(2+ν₀)))]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr h (neg_nonpos.mpr hσ))
    (by positivity)

theorem loss_bound (hγ : VerySoft γ) (hf : PositiveDensity f)
    (hc : Continuous f) (hm : ∀ w, f w ≤ M)
    (hσ : 0 ≤ σ) (hs : γ+(2+ν₀) = -σ) (hk : (1-ν₀)*k = 1)
    (hp : Expected volume (potential 0 f v (2+ν₀)) J) :
    loss γ f v ≤ (Morrey.price γ + J) * M^(σ*k) := by
  have hM := (hf.pos v).trans_le (hm _)
  have hh := loss_split hγ hf hc hm (show 0 < M^(-k) by positivity) hσ hs hp
  rw [Balance.inner hM,Balance.outer hM,show 1-k*(γ+3) = σ*k by
    linarith only [hk,congrArg (fun x => x*k) hs],mul_comm _ J,← add_mul] at hh
  exact hh

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
