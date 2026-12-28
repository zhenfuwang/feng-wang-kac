import FengWangKac.BoltzmannRelaxationEven

/-! # Continuous additive functions on the nonnegative half line -/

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

theorem positive_split (s : ℝ) : max s 0 - max (-s) 0 = s := by
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs,max_eq_right (neg_nonpos.mpr hs),sub_zero]
  rw [max_eq_right hs,max_eq_left (neg_nonneg.mpr hs),zero_sub,neg_neg]

def extension (H : ℝ → ℝ) (s : ℝ) := H (max s 0) - H (max (-s) 0)

theorem extension_add (h : ∀ s t, 0 ≤ s → 0 ≤ t → H (s+t) = H s + H t) (s t : ℝ) :
    extension H (s+t) = extension H s + extension H t := by
  have he : max (s+t) 0 + (max (-s) 0 + max (-t) 0) =
      max (-(s+t)) 0 + (max s 0 + max t 0) := by
    linarith only [positive_split s,positive_split t,positive_split (s+t)]
  have hh := congrArg H he
  have hp (x : ℝ) := le_max_right x (0:ℝ)
  rw [h _ _ (hp _) (add_nonneg (hp _) (hp _)),h _ _ (hp _) (hp _),
    h _ _ (hp _) (add_nonneg (hp _) (hp _)),h _ _ (hp _) (hp _)] at hh
  unfold extension
  linarith only [hh]

theorem linear_profile (hc : Continuous H)
    (h : ∀ s t, 0 ≤ s → 0 ≤ t → H (s+t) = H s + H t) (hs : 0 ≤ s) :
    H s = H 1 * s := by
  have hz : H 0 = 0 := by simpa using (h 0 0 le_rfl le_rfl).symm
  let P : ℝ →+ ℝ := ⟨⟨extension H,by simp [extension]⟩,extension_add h⟩
  have hp : Continuous P := by change Continuous (extension H); unfold extension; fun_prop
  have he (x : ℝ) (hx : 0 ≤ x) : P x = H x := by
    change H (max x 0) - H (max (-x) 0) = _
    rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),hz,sub_zero]
  have hh : P (s*1) = s * P 1 := (P.toRealLinearMap hp).map_smul s 1
  rw [mul_one,he s hs,he 1 zero_le_one,mul_comm s] at hh
  exact hh

end Relaxation

end FengWangKac.Boltzmann
