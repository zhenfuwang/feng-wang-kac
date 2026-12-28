import FengWangKac.BoltzmannRelaxationProduct

/-! # Gaussian smoothing turns the collision defect into a pointwise bound -/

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
variable {U₀ : Orthogonal} {κ : Velocity → ℝ} {φ₀ : ℕ → ℕ} {p₀ : Pair} {a₁ a₂ s₁ s₂ : ℝ}

def prefactor (a : ℝ) := (thermalScale a)^2 * (2 / surface.real univ)

theorem blur_defect (hf : PositiveDensity f) (ha : 0 < a) (p : Pair) (σ : Direction) :
    |product (blur a f) (blur a f) (outgoing p σ) - product (blur a f) (blur a f) p| ≤
      prefactor a * defect f := by
  obtain ⟨U,he⟩ := choose_turn p σ
  have hi := kernel_int hf ha (turnPair U p)
  have hj : Integrable (fun x => kernel a f (turnPair U p) (turnPair U x)) :=
    (turn_preserves U).integrable_comp_of_integrable hi
  rw [← he,blur_product hf,blur_product hf,← integral_preserving (turn_preserves U)
    hi.aestronglyMeasurable,← integral_sub hj (kernel_int hf ha p),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((gap_integrable hf U).const_mul (thermalScale a ^ 2))
    (ae_of_all _ (kernel_bound U f ha p))).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (rotated_mean hf U) (sq_nonneg _)).trans_eq
    (by unfold prefactor; ring)

theorem blur_equilibrium (hf : PositiveDensity f) (hg : Equilibrium f)
    (ha : 0 < a) : Equilibrium (blur a f) := by
  have hd : defect f = 0 := by
    have he : discrepancy f = fun _ => 0 := by
      funext x
      rw [discrepancy,mass,mass,before_reverse,after,hg,before,sub_self,abs_zero]
    rw [defect,he,integral_zero]
  intro p σ
  have h := blur_defect hf ha p σ
  rw [hd,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h

theorem limit_equilibrium (hs : ∀ n, PositiveDensity (seq n)) (ha : 0 < a)
    (hd : Tendsto (fun n => defect (seq n)) atTop (𝓝 0))
    (hl : ∀ v, Tendsto (fun n => blur a (seq n) v) atTop (𝓝 (f v))) :
    Equilibrium f := by
  intro p σ
  have hp (q : Pair) : Tendsto (fun n => product (blur a (seq n)) (blur a (seq n)) q) atTop
      (𝓝 (product f f q)) := (hl _).mul (hl _)
  have hh := le_of_tendsto_of_tendsto' ((hp (outgoing p σ)).sub (hp p)).abs
    (hd.const_mul (prefactor a)) (fun n => blur_defect (hs n) ha p σ)
  rwa [mul_zero,abs_nonpos_iff,sub_eq_zero] at hh

end Relaxation

end FengWangKac.Boltzmann
