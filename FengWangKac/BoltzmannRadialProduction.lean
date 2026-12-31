import FengWangKac.BoltzmannRadialCost

/-! # A radial Fisher penalty without a strict spherical gap -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace Radial

open Approximation
variable {seq : ℕ → Velocity → ℝ}
variable {κ θ₁ ℓ α₀ α₁ ζ ζ₀ : ℝ} {σ₁ : ℕ → ℕ}
variable {p₁' p₂' z z' Y M N a₀ b₀ c₀ P₁ P₂ H₁ H₂ u₁ u₂ w₁ w₂ σ₀ ρ₁ δ₁ δ₂ B₁ B₂ A₀ : ℝ}

theorem reversal (γ : ℝ) (hf : PositiveDensity f) (x : Event) :
    pairedWork γ f (before x) (after x) + pairedWork γ f (after x) (before x) ≤
      2*(remainder γ f x - dissipation f x - cost γ f x) := by
  have hr : speed (after x) = speed (before x) := speed_outgoing _ _
  have hp := product_pos hf (before x)
  have hq := product_pos hf (after x)
  rw [reversal_identity _ _ _ _ hr,norm_sub_rev (rotation f (after x)),remainder,dissipation,cost]
  have hx := min_le_right (remainder 1 f x)
    (square (product f f (before x)) (product f f (after x))
      (γ/speed x.1) (component f (after x)-component f (before x)))
  have he := exact_square hp hq (γ/speed (before x))
    (component f (after x)-component f (before x))
  have hn := mul_nonneg (add_pos hp hq).le
    (sq_nonneg ‖parallel f (after x)-parallel f (before x)‖)
  dsimp only [before] at hx he hn ⊢
  linarith only [hx,he,hn]

theorem potential (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) :
    2 * (∫ v, Fisher.potential f v * Q (full b γ) f f v) ≤
      (∫ x, balance γ f x ∂(full b γ).law) - ∫ x, cost γ f x ∂(full b γ).law := by
  rw [potential_integral hf (operator_domain hf hb hc hγ),(linearization_integral hf hb hc hγ).2]
  have hi : Integrable (variation γ f) (full b γ).law := by
    rw [variation_eq]
    exact (information_test hf).integrable hf hc hγ
  have hh := balance_integrable hf hb hγ
  have hj := cost_int hf.slice hb hγ
  obtain ⟨hd,he⟩ := double_variation hi
  rw [← he,← integral_sub hh hj]
  refine half_integral (full b γ).reverse_preserving hd (hh.sub hj) (fun x => ?_)
  rw [doubleVariation,doubleVariation,before_reverse,after_reverse]
  exact reversal γ hf.density x

theorem production (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hs : SphereGap (unfolded b) Λ) (hg : γ^2 ≤ 4*Λ) :
    (∫ v, Fisher.potential f v * softQ b γ f v) + diss b γ f / 2 ≤ 0 := by
  have he := fun n => (stepSize_range zero_lt_one n).1
  have hr := tilt_limit b (π/2) γ hb.exponent.1 he (stepSize_limit 1)
  have hc := fun n => hb.tilted_cutoff (he n)
  have h₁ := test_limit hr (potential_test hf) hf.slice hb.folded hc hγ
  have h₂ := law_limit hr ((measurable_remainder hf γ).sub (measurable_dissipation hf))
    (balance_integrable hf hb.folded hγ)
  have h₃ := law_limit hr (cost_meas hf.slice.continuous.measurable γ) (cost_int hf.slice hb.folded hγ)
  have h₄ := le_of_tendsto_of_tendsto' (h₁.const_mul 2) (h₂.sub h₃) (fun n =>
    potential hf (tilt_folded hb.folded hb.exponent.1 (he n) _) (hc n) hγ)
  have h₅ := hs.balance hg hf hb.folded hγ
  unfold diss
  unfold balance at h₄
  linarith only [h₄,h₅]

end Radial
end Fisher
end FengWangKac.Boltzmann
