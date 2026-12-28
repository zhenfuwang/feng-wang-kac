import FengWangKac.BoltzmannAppendixJetPair

/-! # The same angular saving for first and second derivative compression -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
namespace Transport
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}

def discount (θ a b : ℝ) := max 0 ((3/4-θ^2)*b - 4*θ^2*a)

theorem compressed_discount (ha : 0 ≤ a) (hb : 0 ≤ B) (hθ : FoldAngle θ)
    (F : Frame) (hξ : ‖ξ‖ = 1) :
    compressed θ F a B ξ ^ 2 ≤ a + B - discount θ a B := by
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,discount,max_le_iff]
  refine ⟨sub_nonneg.mpr (compressed_sq ha hb θ F hξ),?_⟩
  have he := pow_le_pow_left₀ (compressed_nonneg _ _ _ _ _)
    (compressed_local hθ F hξ a B) 2
  have hx := sq_nonneg (2*θ*√a - √B/2)
  have ha' := sq_sqrt ha
  have hb' := sq_sqrt hb
  linear_combination he + hx + (1+4*θ^2)*ha' + (θ^2+1/4)*hb'

theorem compressed_product (ha : 0 ≤ a) (hb : 0 ≤ B) (hθ : FoldAngle θ)
    (F : Frame) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    compressed θ F a B ξ * compressed θ F a B η ≤ a + B - discount θ a B := by
  linarith only [compressed_discount ha hb hθ F hξ,compressed_discount ha hb hθ F hη,
    sq_nonneg (compressed θ F a B ξ - compressed θ F a B η)]

def slopeGain (f : Velocity → ℝ) (θ : ℝ) (F : Frame) (a b ξ : Velocity) :=
  pairSlope f a b (leftJet θ F ξ) (rightJet θ F ξ)

def bendGain (f : Velocity → ℝ) (θ : ℝ) (F : Frame) (a b ξ η : Velocity) :=
  pairBend f a b (leftJet θ F ξ) (rightJet θ F ξ) (leftJet θ F η) (rightJet θ F η)

theorem slopeGain_sq (hw : Weight f c C s A) (hg : SlopeCap f C s K) (hk : 0 ≤ K)
    (hθ : FoldAngle θ) (F : Frame) (a b : Velocity) (hξ : ‖ξ‖ = 1) :
    slopeGain f θ F a b ξ ^ 2 ≤ K * (height C s f a + height C s f b -
      discount θ (height C s f a) (height C s f b)) := by
  have he := pow_le_pow_left₀ (abs_nonneg _)
    (pairSlope_bound hg hk a b (leftJet θ F ξ) (rightJet θ F ξ)) 2
  rw [sq_abs,mul_pow,sq_sqrt hk] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (compressed_discount (hw.positive a).le (hw.positive b).le hθ F hξ) hk)

theorem bendGain_abs (hw : Weight f c C s A) (hg : SlopeCap f C s K)
    (hh : BendCap f C s K) (hk : 0 ≤ K) (hθ : FoldAngle θ) (F : Frame)
    (a b : Velocity) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) :
    |bendGain f θ F a b ξ η| ≤ K * (height C s f a + height C s f b -
      discount θ (height C s f a) (height C s f b)) := by
  have he := pairBend_bound hw hg hh hk a b
    (leftJet θ F ξ) (rightJet θ F ξ) (leftJet θ F η) (rightJet θ F η)
  rw [mul_assoc K] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (compressed_product (hw.positive a).le (hw.positive b).le hθ F hξ hη) hk)

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
