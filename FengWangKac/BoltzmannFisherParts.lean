import FengWangKac.BoltzmannFisherPotential

/-! # The Fisher supporting test and the cutoff production bound -/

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

theorem potential_integral (hf : Datum f C a L) (hg : Domain g) :
    (∫ v, potential f v * g v) = ∫ v, linearization f g v := by
  obtain ⟨hi,hj,he⟩ := trace_parts hf hg
  have ht := information_test hf
  have hh := hg.weighted ht.scalar ht.nonneg ht.value
  simp only [potential,sub_mul,mul_assoc,linearization,action,map_smul,smul_eq_mul]
  rw [integral_sub hh (hj.const_mul _),integral_add hh (hi.const_mul _),
    integral_const_mul,integral_const_mul,he]
  ring

theorem balance_integrable (hf : Datum f C a L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (balance γ f) (full b γ).law :=
  (remainder_integrable hf hb hγ).sub (dissipation_integrable hf hb hγ)

theorem potential_bound (hf : Datum f C a L) (hb : b.Folded) (hc : b.Cutoff)
    (hγ : VerySoft γ) :
    2 * (∫ v, potential f v * Q (full b γ) f f v) ≤ ∫ x, balance γ f x ∂(full b γ).law := by
  rw [potential_integral hf (operator_domain hf hb hc hγ),(linearization_integral hf hb hc hγ).2]
  refine variation_le hf.density ?_ (balance_integrable hf hb hγ)
  rw [variation_eq]
  exact (information_test hf).integrable hf hc hγ

end Fisher

end FengWangKac.Boltzmann
