import FengWangKac.BoltzmannTruncatedWindowSum
import FengWangKac.BoltzmannTruncatedWindowEnvelope

/-! # Uniform logarithmic divergence at any singular time -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TruncatedWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial hiding frequency
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}
open MixedWindow
variable {X₀ X₂ Y₂ M₁ M₂ D₃ N₂ N₃ a₄ b₂ : ℝ} {b₃ : ℕ} {F₂ : ℕ → ℝ}
variable {g₂ : ℕ → ℕ} {m₂ : ℕ}
open FrequentWindow
variable {Z₂ : ℝ → ℝ} {q₂ : ℝ}

theorem lower (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hq₁ : 0 < q₁) (hp : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ ≤ 1) :
    ∃ ε > (0:ℝ), ∀ T > (0:ℝ), ¬ LocallyBounded u T →
      ∀ U < T, ∀ᶠ n : ℕ in atTop,
        ∀ Z₂, Envelope u U T p₁ q₁ (MixedWindow.weight γ P q₁) Z₂ →
          ε*n < action Z₂ U T n := by
  obtain ⟨m,hm,H,hH,c,hc',k,hk,hh⟩ := common hl hb hc hP he
  let δ := min 1 ((k q₁)^q₁⁻¹)
  have hδ : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos (hk q₁) _)
  have hδ' : δ^q₁ ≤ k q₁ := (Real.rpow_le_rpow hδ.le (min_le_right _ _) hq₁.le).trans_eq
    (Real.rpow_inv_rpow (hk q₁).le hq₁.ne')
  refine ⟨δ*c/(4*m),by positivity,?_⟩
  intro T ht hs U hu
  obtain ⟨g₂,hg,hf⟩ := hh T ht hs
  let F := fun i : ℕ => U ≤ T-H/(2:ℝ)^i ∧ good u T p₁ q₁
    (MixedWindow.weight γ P q₁) (-γ-2) 1 (k q₁) c H (2^i)
  have h₀ : ∀ᶠ i in atTop, g₂ i ≤ m*i ∧ F (g₂ i) := by
    have ht' := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp
      hg.tendsto_atTop
    filter_upwards [ht'.eventually (eventually_ge_atTop (H/(T-U))),
      hf p₁ q₁ hq₁.le hp hscale hstop 1 one_pos] with i hi hv
    refine ⟨hv.1,?_,hv.2⟩
    have hq : H/(2:ℝ)^(g₂ i) ≤ T-U := (div_le_iff₀ (by positivity)).mpr
      (((div_le_iff₀ (sub_pos.mpr hu)).mp hi).trans_eq (mul_comm _ _))
    exact le_sub_comm.mp hq
  filter_upwards [counting (P := F) hm hg h₀] with n hn
  intro Z₂ hz
  have hv := paid (P := F) hz.meas hz.nn hδ (min_le_left _ _) n
    (fun _ hi => layer_lower hz hδ hδ' hq₁ (by linarith only [hc,hb.exponent.1]) hi.1 hi.2)
  have he : (n:ℝ) < 2*m*((FrequentWindow.indices F n).card:ℝ) := by exact_mod_cast hn
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_left he (mul_pos hδ hc'),
    mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg m : 0 ≤ (m:ℝ))]

end TruncatedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
