import FengWangKac.BoltzmannCoerciveBall

/-! # Each invertible displacement produces a locally equicontinuous family -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

abbrev Operator := (Velocity → ℝ) → Velocity → ℝ

def Regularizes (c A : ℝ) (O : Operator) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ K > (0:ℝ),
    ∀ {C a r : ℝ} {f g : Velocity → ℝ}, Trial c C a A g f r → OnBall R K (O (signal r f g))

theorem average_regular (h : Change T₀) (hc : 0 < c) (A : ℝ) :
    Regularizes c A (average T₀) := by
  intro R hR
  obtain ⟨K,hK,_,hk⟩ := h.control
  have h₀ := one_pos.trans_le hK
  have h₁ := one_pos.trans_le hR
  obtain ⟨B,hB,hb⟩ := translate_local h hc A R (1 + K*(R+R))
  refine ⟨K*B,mul_pos h₀ hB,?_⟩
  intro C a r f g d
  constructor
  · intro v hv
    exact ((hb d v hv).tent_bound (le_add_of_nonneg_right (by positivity))).trans (le_mul_of_one_le_left hB.le hK)
  intro v w hv hw
  obtain ⟨u,hu,hd⟩ := hk (v-w)
  have h₃ : 1 + ‖u‖ ≤ 1 + K*(R+R) := add_le_add le_rfl
    (hd.trans (mul_le_mul_of_nonneg_left ((norm_sub_le v w).trans (add_le_add hv hw)) h₀.le))
  rw [shift_average h d hu,dist_eq_norm]
  refine ((hb d v hv).shift h₃).trans ?_
  exact (mul_le_mul_of_nonneg_right hd hB.le).trans_eq (by ring)

variable {O O' : Operator}

theorem Regularizes.add (h : Regularizes c A O) (h' : Regularizes c A O') :
    Regularizes c A (O+O') := by
  intro R hR
  obtain ⟨K,hK,h₁⟩ := h R hR
  obtain ⟨B,hB,h₂⟩ := h' R hR
  exact ⟨K+B,by positivity,fun d => (h₁ d).add (h₂ d)⟩

theorem Regularizes.sub (h : Regularizes c A O) (h' : Regularizes c A O') :
    Regularizes c A (O-O') := by
  intro R hR
  obtain ⟨K,hK,h₁⟩ := h R hR
  obtain ⟨B,hB,h₂⟩ := h' R hR
  exact ⟨K+B,by positivity,fun d => (h₁ d).sub (h₂ d)⟩

theorem Regularizes.scale (h : Regularizes c A O) (hs : 0 < s) :
    Regularizes c A (s • O) := by
  intro R hR
  obtain ⟨K,hK,h₁⟩ := h R hR
  exact ⟨|s| * K,by positivity,fun d => (h₁ d).scale _⟩

end HardRelaxation

end FengWangKac.Boltzmann
