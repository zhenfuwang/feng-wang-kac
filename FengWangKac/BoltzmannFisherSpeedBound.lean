import FengWangKac.BoltzmannFisherScoreBound

/-! # Cancellation of the radial derivative of the speed kernel -/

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

def massChange (f : Velocity → ℝ) (x : Event) :=
  product f f (after x) - product f f (before x)

theorem massChange_bound (hf : LogSlice f c C a A L) (x : Event) :
    |massChange f x| ≤ 2*C^2*pairBell a x.1 := by
  rw [massChange]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (product_pos hf.density _),abs_of_pos (product_pos hf.density _),mul_assoc,two_mul]
  exact add_le_add (hf.bounds.outgoing_upper x) (hf.bounds.pair_upper x.1)

theorem massChange_linear (hf : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    |massChange f (p,σ)| ≤ C^2 * pairBell a p * (2*L*pairSize p*speed p) := by
  have hl := hf.logControl.nonneg
  have he : 0 ≤ pairBell a p := (exp_pos _).le
  have hs : √(pairSize p) ≤ pairSize p := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨(pairSize_pos _).le,by nlinarith only [pairSize_one p]⟩
  exact (density_gap hf p σ).trans (mul_le_mul_of_nonneg_left
    ((hf.log_shift p σ).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hs (by positivity)) (shift_le_speed _ _) (norm_nonneg _)
      (mul_nonneg (by positivity) (pairSize_pos _).le))) (by positivity))

theorem speed_bound (hf : LogSlice f c C a A L) (γ : ℝ) (x : Event) :
    |γ / speed x.1 * massChange f x| ≤
      2 * |γ| * C^2*L * (pairBell a x.1 * pairSize x.1) := by
  have he : 0 ≤ pairBell a x.1 := (exp_pos _).le
  have ht := pairSize_pos x.1
  have hl := hf.logControl.nonneg
  by_cases hs : speed x.1 = 0
  · rw [hs,div_zero,zero_mul,abs_zero]
    positivity
  rw [abs_mul,abs_div,abs_of_nonneg (speed_nonneg x.1)]
  refine (mul_le_mul_of_nonneg_left (massChange_linear hf x.1 x.2)
    (div_nonneg (abs_nonneg _) (speed_nonneg _))).trans_eq ?_
  field_simp

end Fisher

end FengWangKac.Boltzmann
