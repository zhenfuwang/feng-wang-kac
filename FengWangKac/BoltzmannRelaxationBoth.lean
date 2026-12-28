import FengWangKac.BoltzmannRelaxationMixed

/-! # Two-particle integrals with the two velocity labels exchanged -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Relaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix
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
variable {x₀ y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}

def both (H : Pair → ℝ) (p : Pair) := H p + H p.swap

theorem both_integral {H : Pair → ℝ} (hi : Integrable H) :
    Integrable (both H) ∧ (∫ p, both H p) = 2 * ∫ p, H p := by
  have hj : Integrable (fun p : Pair => H p.swap) := hi.swap
  have he : (∫ p : Pair, H p.swap) = ∫ p, H p := integral_prod_swap H
  refine ⟨hi.add hj,?_⟩
  rw [show both H = fun p => H p + H p.swap from rfl,integral_add hi hj,he,two_mul]

theorem first_moment (hf : LogSlice f c C a A L) :
    Integrable (both (product (weight 3 f) f)) ∧
      (∫ p, both (product (weight 3 f) f) p) = 2 * moment 3 f := by
  have hi : Integrable (product (weight 3 f) f) :=
    (weight_int hf (by decide)).mul_prod hf.density.integrable
  have he : (∫ p, product (weight 3 f) f p) = moment 3 f := by
    refine (integral_prod_mul (weight 3 f) f).trans ?_
    rw [hf.density.mass,mul_one]
    rfl
  exact ⟨(both_integral hi).1,(both_integral hi).2.trans (by rw [he])⟩

def costPair (γ A R : ℝ) (f : Velocity → ℝ) (p : Pair) :=
  product f f p * penalty γ A R p

theorem cost_decomp (γ A R : ℝ) (f : Velocity → ℝ) :
    costPair γ A R f = fun p => 2*A*R^3 * product f f p + 512 * both (mixed γ f) p -
      A * both (product (weight 3 f) f) p := by
  funext p
  simp only [costPair,penalty,budget,both,mixed_eq,speed_swap,product_swap,Prod.fst_swap,Prod.snd_swap]
  unfold product weight
  simp only [Prod.fst_swap,Prod.snd_swap]
  ring

end Relaxation

end FengWangKac.Boltzmann
