import FengWangKac.BoltzmannMatchingCreation

/-! # Gain and loss estimates for one large collision -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Matching

theorem step_floor (hw : W.pair.Bounded K) (hm : MeasurableSet A₁)
    (i j : Fin n) (R : ℝ) (V : Configuration n) :
    -(2*K) ≤ step W i j (observable R A₁) V := by
  have hi : Integrable (fun σ => W (extract i j V,σ)) surface := hw.integrable _
  refine le_trans ?_ (integral_mono (hi.mul_const (-2)) (jump_integrable hw hm i j R V)
    (fun σ => mul_le_mul_of_nonneg_left (jump_lower hm i j R V σ) (W.nonneg _)))
  rw [integral_mul_const]
  have he : (∫ σ, W (extract i j V,σ) ∂surface) ≤ K := hw.bound _
  linarith only [he]

theorem Creates.step_gain (h : Creates W H₁ H₂ H₃ A₁ R a) (hw : W.pair.Bounded K)
    (hr : Remote H₁ A₁) (hm : MeasurableSet A₁) (hE : Symmetric A₁) (hR : 1 ≤ R)
    (hij : i < j) (hp : V i ∈ H₂) (hq : V j ∈ H₃) :
    a ≤ step W i j (observable R A₁) V := by
  obtain ⟨hi,hj⟩ := h.unmarked _ hp _ hq
  obtain ⟨S,hS,ha,hg⟩ := h.hit _ hp _ hq
  rw [← integral_indicator hS] at ha
  have hu : Integrable (fun σ => W (extract i j V,σ)) surface := hw.integrable _
  refine ha.trans (integral_mono (hu.indicator hS) (jump_integrable hw hm i j R V) ?_)
  intro σ
  by_cases hs : σ ∈ S
  · rw [indicator_of_mem hs]
    exact le_mul_of_one_le_right (W.nonneg _) (hr.jump_gain hm hE hR hij hi hj (hg _ hs))
  rw [indicator_of_notMem hs]
  exact mul_nonneg (W.nonneg _) (hr.jump_nonneg hm hE hR hi hj σ)

theorem Creates.step_lower (h : Creates W H₁ H₂ H₃ A₁ R a) (hw : W.pair.Bounded K)
    (hr : Remote H₁ A₁) (hm : MeasurableSet A₁) (hE : Symmetric A₁) (hR : 1 ≤ R)
    (hij : i < j) (V : Configuration n) :
    a * inputs H₂ H₃ (extract i j V) - 2*K*(mark H₁ (V i) + mark H₁ (V j)) ≤
      step W i j (observable R A₁) V := by
  have hu := mul_nonneg two_pos.le hw.nonneg
  have hi := mark_nonneg H₁ (V i)
  have hj := mark_nonneg H₁ (V j)
  by_cases hhit : V i ∈ H₂ ∧ V j ∈ H₃
  · have he : inputs H₂ H₃ (extract i j V) = 1 := by
      simp [inputs,mark,extract,hhit.1,hhit.2]
    rw [he,mul_one]
    exact (sub_le_self _ (mul_nonneg hu (add_nonneg hi hj))).trans
      (h.step_gain hw hr hm hE hR hij hhit.1 hhit.2)
  have hz : inputs H₂ H₃ (extract i j V) = 0 := by
    by_cases hp : V i ∈ H₂
    · simp [inputs,mark,extract,show V j ∉ H₃ from fun hq => hhit ⟨hp,hq⟩]
    simp [inputs,mark,extract,hp]
  rw [hz,mul_zero,zero_sub]
  by_cases hd : V i ∈ H₁ ∨ V j ∈ H₁
  · refine le_trans (neg_le_neg (le_mul_of_one_le_right hu ?_)) (step_floor hw hm i j R V)
    rcases hd with hx|hx
    · rw [show mark H₁ (V i) = 1 from indicator_of_mem hx _]
      exact le_add_of_nonneg_right hj
    rw [show mark H₁ (V j) = 1 from indicator_of_mem hx _]
    exact le_add_of_nonneg_left hi
  exact (neg_nonpos.mpr (mul_nonneg hu (add_nonneg hi hj))).trans
    (integral_nonneg fun σ => mul_nonneg (W.nonneg _)
      (hr.jump_nonneg hm hE hR (not_or.mp hd).1 (not_or.mp hd).2 σ))

end Matching

end FengWangKac.Boltzmann
