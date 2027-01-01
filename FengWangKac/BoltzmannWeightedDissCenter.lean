import FengWangKac.BoltzmannWeightedDissGrazing

/-! # Comparison of polynomially weighted and unweighted translation losses -/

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
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable {m : ℕ}
variable (j₀ : ℕ)
namespace Retained
open Weighted

theorem floor_swap (q : Pair) : floorWeight j₀ q.swap = floorWeight j₀ q := by
  have he : energy q.swap = energy q := by simp [energy,add_comm]
  simp [floorWeight,midpoint,margin,allowance,he]

theorem pair_loss (f : Velocity → ℝ) (p q : Pair) :
    ‖parallel f p - parallel f q‖^2 ≤ 16*(gain j₀ f p q + gain j₀ f p.swap q.swap) := by
  have hy := gain_nonneg j₀ f p.swap q.swap
  have hu := (surplus_bounds j₀ q).1
  by_cases h : 1 ≤ 2*floorWeight j₀ q
  · rw [gain]
    linarith only [hy,sq_nonneg ‖parallel f p - parallel f q‖,mul_nonneg hu (sq_nonneg ‖increment f p q‖),
      mul_le_mul_of_nonneg_right h (sq_nonneg ‖parallel f p - parallel f q‖)]
  have hw (v : Velocity) : 1 ≤ weight j₀ v := by
    rw [weight_bracket]
    exact one_le_pow₀ (bracket_ge_one v)
  have h₁ : 1 ≤ 2*surplus j₀ q := by unfold surplus; linarith only [hw q.1,h]
  have h₂ : 1 ≤ 2*surplus j₀ q.swap := by
    rw [surplus,floor_swap]; linarith only [hw q.swap.1,h]
  have he : parallel f p - parallel f q = increment f p q + increment f p.swap q.swap := by
    rw [parallel,parallel,add_sub_add_comm]; rfl
  have hd := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (increment f p q)
    (increment f p.swap q.swap)) 2
  rw [← he] at hd
  rw [gain,gain]
  linarith only [hd,sq_nonneg (‖increment f p q‖ - ‖increment f p.swap q.swap‖),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg ‖increment f p q‖),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖increment f p.swap q.swap‖),
    mul_nonneg (floor_nonneg j₀ q) (sq_nonneg ‖parallel f p - parallel f q‖),
    mul_nonneg (floor_nonneg j₀ q.swap) (sq_nonneg ‖parallel f p.swap - parallel f q.swap‖)]

theorem event_loss (hf : PositiveDensity f) (x : Event) :
    product f f (before x) * ‖parallel f (before x)-parallel f (after x)‖^2 ≤
      16*(cost j₀ f x + cost j₀ f (exchange x)) := by
  have he : product f f (before x).swap = product f f (before x) := by
    simp [product,mul_comm]
  rw [cost,cost,before_exchange,after_exchange,he,← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pair_loss j₀ f _ _) (product_pos hf _).le

set_option maxHeartbeats 600000 in
theorem combine_costs {F G : Event → ℝ} (hi : Integrable F W.law)
    (hg : Integrable G W.law)
    (h : ∀ x, G x ≤ 4*((F x + F (exchange x)) +
      (F (reversal x) + F (exchange (reversal x))))) :
    (∫ x, G x ∂W.law) ≤ 16*(∫ x, F x ∂W.law) := by
  let H : Event → ℝ := F + fun x => F (exchange x)
  have hj : Integrable (fun x => F (exchange x)) W.law :=
    W.exchange_preserving.integrable_comp_of_integrable hi
  have hh : Integrable H W.law := hi.add hj
  have hr : Integrable (fun x => H (reversal x)) W.law :=
    W.reverse_preserving.integrable_comp_of_integrable hh
  have he : (∫ x, H x ∂W.law) = 2*(∫ x, F x ∂W.law) := by
    calc
      _ = (∫ x, F x ∂W.law) + (∫ x, F (exchange x) ∂W.law) := integral_add hi hj
      _ = _ := by
        rw [two_mul]
        exact congrArg (fun y => (∫ x, F x ∂W.law) + y)
          (W.exchange_preserving.integral_comp' F)
  calc
    _ ≤ ∫ x, 4*(H x + H (reversal x)) ∂W.law :=
      integral_mono hg ((hh.add hr).const_mul 4) h
    _ = 4*(∫ x, H x + H (reversal x) ∂W.law) := integral_const_mul _ _
    _ = 4*((∫ x, H x ∂W.law) + (∫ x, H (reversal x) ∂W.law)) :=
      congrArg (fun z => 4*z) (integral_add hh hr)
    _ = 4*((∫ x, H x ∂W.law) + (∫ x, H x ∂W.law)) :=
      congrArg (fun z => 4*((∫ x, H x ∂W.law) + z)) (W.reverse_preserving.integral_comp' H)
    _ = _ := by rw [he]; ring

theorem center_bound (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Center.diss b γ f ≤ 16*diss j₀ b γ f := by
  refine combine_costs (cost_integrable j₀ hf hb hγ) (Center.cost_integrable hf hb hγ) ?_
  intro x
  have h₁ := event_loss j₀ hf.density x
  have h₂ := event_loss j₀ hf.density (reversal x)
  rw [before_reverse,after_reverse,norm_sub_rev] at h₂
  unfold Center.cost
  linarith only [h₁,h₂]

end Retained
end PowerWeight
end Fisher
end FengWangKac.Boltzmann
