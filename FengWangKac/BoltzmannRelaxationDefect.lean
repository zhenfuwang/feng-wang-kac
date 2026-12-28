import FengWangKac.BoltzmannRelaxationScalar

/-! # Controlling the unweighted collision defect by a small angular error and the dissipation -/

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
variable {x x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
variable {x y₀ x₁ y₁ x₂ y₂ X₀ Y₀ G₁ K₂ a₀ b₀ d₀' δ₀ : ℝ} {i₁ j₁ : ℕ}
variable {seq : ℕ → Velocity → ℝ} {times : ℕ → ℝ}

def mass (f : Velocity → ℝ) (x : Event) := product f f (before x)

def discrepancy (f : Velocity → ℝ) (x : Event) := |mass f (reversal x) - mass f x|

def defect (f : Velocity → ℝ) := ∫ x, discrepancy f x ∂events

def expense (b : Angular) (n : ℕ) (ε : ℝ) (f : Velocity → ℝ) (x : Event) :=
  omitted b n (cosine x.1 x.2) * mass f x + ε * (compensation x.1 * mass f x)

def paid (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (x : Event) :=
  full b γ x * LongTime.dissipationDensity f x

theorem factor {x : Event} (hγ : VerySoft γ) (hr : 0 < speed x.1) (b : Angular)
    (hε : 0 < ε) (n : ℕ) :
    1 - omitted b n (cosine x.1 x.2) ≤
      (n/ε * full b γ x) * (ε * compensation x.1) := by
  obtain ⟨p,σ⟩ := x
  change 0 < speed p at hr
  rw [omitted,sub_sub_cancel,full_eq hr.ne']
  refine (min_le_right _ _).trans ?_
  have hh := mul_le_mul_of_nonneg_left (comp_lower hγ hr)
    (mul_nonneg (Nat.cast_nonneg n) (b.nonneg (cosine p σ)))
  simp only [mul_one] at hh
  exact hh.trans_eq (by field_simp)

theorem discrepancy_bound (hf : PositiveDensity f) (hγ : VerySoft γ)
    (b : Angular) (hε : 0 < ε) (n : ℕ) (x : Event) :
    discrepancy f x ≤ expense b n ε f x + expense b n ε f (reversal x) +
      (n/ε) * paid b γ f x := by
  rw [discrepancy,expense,expense,reverse_comp,reverse_cosine,paid]
  unfold mass
  rw [before_reverse]
  by_cases he : speed x.1 = 0
  · have ha : after x = before x := unchanged (sub_eq_zero.mp (norm_eq_zero.mp he)) _
    rw [ha,sub_self,abs_zero]
    have hm := (omitted_range b n (cosine x.1 x.2)).1
    have hp := product_pos hf (before x)
    have hs := comp_pos x.1
    have hd := mul_nonneg ((full b γ).nonneg x) (dissipation_positive hf x)
    positivity
  have hh := split_scalar (product_pos hf (after x)) (product_pos hf (before x))
    (mul_pos hε (comp_pos x.1)) (omitted_range b n (cosine x.1 x.2))
    (factor (x := x) hγ ((speed_nonneg _).lt_of_ne (Ne.symm he)) b hε n)
  unfold LongTime.dissipationDensity
  exact hh.trans_eq (by ring)

end Relaxation

end FengWangKac.Boltzmann
