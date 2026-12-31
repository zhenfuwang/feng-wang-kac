import FengWangKac.BoltzmannRadialCost

/-! # Scale invariant comparison of the radial cost and the angular defect -/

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

def tax (a d p q : ℝ) :=
  min (mismatch a d) ((a+d)*(q-p-ratio a d)^2)

theorem tax_nn (ha : 0 < a) (hd : 0 < d) (p q : ℝ) : 0 ≤ tax a d p q :=
  le_min (div_nonneg (sq_nonneg _) (add_pos ha hd).le)
    (mul_nonneg (add_pos ha hd).le (sq_nonneg _))

theorem tax_swap (a d p q : ℝ) : tax a d p q = tax d a q p := by
  unfold tax mismatch ratio
  rw [add_comm a d,show a-d = -(d-a) by ring,neg_sq,neg_div]
  congr 1
  rw [show q-p- -((d-a)/(d+a)) = -(p-q-(d-a)/(d+a)) by ring,neg_sq]

theorem tax_bound (ha : 0 < a) (hd : 0 < d) (hs : 0 < s) (hg : γ ≤ -2)
    (p q : ℝ) :
    tax a d (s*p/(2*γ)) (s*q/(2*γ)) ≤
      s^2*min ((1/s)^2*mismatch a d) (square a d (γ/s) (q-p)) := by
  have hγ : γ ≠ 0 := by linarith
  rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
  refine min_le_min (le_of_eq (by field_simp)) ?_
  have he : s^2*square a d (γ/s) (q-p) =
      γ^2 * ((a+d)*(s*q/(2*γ)-s*p/(2*γ)-ratio a d)^2) := by
    unfold square
    field_simp
    ring
  rw [he]
  exact le_mul_of_one_le_left (by positivity) (by nlinarith)

def slope (γ : ℝ) (f : Velocity → ℝ) (p : Pair) :=
  speed p * component f p / (2*γ)

theorem cost_bound (hf : PositiveDensity f) (hγ : VerySoft γ) (x : Event)
    (hx : 0 < speed x.1) :
    tax (product f f (before x)) (product f f (after x))
      (slope γ f (before x)) (slope γ f (after x)) ≤ speed x.1^2 * cost γ f x := by
  rw [slope,slope,show speed (after x) = speed x.1 from speed_outgoing _ _]
  exact tax_bound (product_pos hf _) (product_pos hf _) hx hγ.2 _ _

theorem relation (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) :
    ratio a c + ratio c d - ratio a d = ratio a c * ratio c d * ratio a d := by
  unfold ratio
  field_simp
  ring

end Radial
end Fisher
end FengWangKac.Boltzmann
