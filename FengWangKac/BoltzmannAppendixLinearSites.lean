import FengWangKac.BoltzmannAppendixRayEstimate

/-! # The incoming, outgoing and half-angle projections on spoke space -/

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
variable {V₁ V₂ V₃ X₀ : Velocity} {F₀ F₁ F₂ : Frame} {x₁ x₂ z₀ : Spin} {r₁ r₂ α₁ α₂ N : ℝ}
variable {a₁ a₂ b₁ b₂ : Velocity} {𝒜 𝒝 : Bilinear} {𝒢 ℋ : Covector}
variable {ζ ι D₀ D₁ D₂ G₀ G₁ G₂ A₀ A₁ A₂ : ℝ}
variable {Φ Ψ Φ₁ Φ₂ : RayField} {y y₁ y₂ : RayPoint}
variable {P₁ P₂ P₃ P₄ : Projection} {d₁ d₂ : RayPoint}

def observation : Projection := ContinuousLinearMap.fst ℝ Velocity Pair
def longitudinal : Projection :=
  (ContinuousLinearMap.fst ℝ Velocity Velocity).comp (ContinuousLinearMap.snd ℝ Velocity Pair)
def lateral : Projection :=
  (ContinuousLinearMap.snd ℝ Velocity Velocity).comp (ContinuousLinearMap.snd ℝ Velocity Pair)

def incoming : Projection := observation - longitudinal
def impulse (θ : ℝ) : Projection := ((cos θ - 1)/2) • longitudinal + (sin θ/2) • lateral
def fired (θ : ℝ) := observation + impulse θ
def returned (θ : ℝ) := incoming - impulse θ
def shifted (θ : ℝ) := observation + tan (θ/2) • lateral

theorem observation_eq (y : RayPoint) : observation y = y.1 := rfl
theorem longitudinal_eq (y : RayPoint) : longitudinal y = y.2.1 := rfl
theorem lateral_eq (y : RayPoint) : lateral y = y.2.2 := rfl
theorem incoming_eq (y : RayPoint) : incoming y = y.1 - y.2.1 := rfl

@[simp] theorem observation_at (v : Velocity) (x : Spin) : observation (node v x) = v := rfl

@[simp] theorem incoming_at (v : Velocity) (x : Spin) : incoming (node v x) = partner v x := by
  rw [node_eq,incoming_eq]
  rfl

@[simp] theorem impulse_at (v : Velocity) (x : Spin) (θ : ℝ) :
    impulse θ (node v x) = kick θ x := by
  rw [node_eq,kick_columns]
  rfl

@[simp] theorem fired_at (v : Velocity) (x : Spin) (θ : ℝ) :
    fired θ (node v x) = post v x θ := by
  rw [fired,ContinuousLinearMap.add_apply,observation_at,impulse_at]
  rfl

@[simp] theorem returned_at (v : Velocity) (x : Spin) (θ : ℝ) :
    returned θ (node v x) = other v x θ := by
  rw [returned,ContinuousLinearMap.sub_apply,incoming_at,impulse_at]
  rfl

@[simp] theorem shifted_at (v : Velocity) (x : Spin) (θ : ℝ) :
    shifted θ (node v x) = v + recoil θ x := by
  rw [node_eq]
  rfl

theorem observation_op : ‖observation‖ ≤ 1 := by
  refine observation.opNorm_le_bound zero_le_one fun y => ?_
  rw [observation_eq,one_mul,Prod.norm_def]
  exact le_max_left _ _

theorem longitudinal_op : ‖longitudinal‖ ≤ 1 := by
  refine longitudinal.opNorm_le_bound zero_le_one fun y => ?_
  simp only [longitudinal_eq,one_mul,Prod.norm_def]
  exact (le_max_left _ _).trans (le_max_right _ _)

theorem lateral_op : ‖lateral‖ ≤ 1 := by
  refine lateral.opNorm_le_bound zero_le_one fun y => ?_
  simp only [lateral_eq,one_mul,Prod.norm_def]
  exact (le_max_right _ _).trans (le_max_right _ _)

theorem incoming_op : ‖incoming‖ ≤ 2 := by
  exact (norm_sub_le observation longitudinal).trans
    ((add_le_add observation_op longitudinal_op).trans_eq (by norm_num))

theorem impulse_op (hθ : FoldAngle θ) : ‖impulse θ‖ ≤ 1 := by
  have ha : |(cos θ - 1)/2| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith only [hθ.cos_nonneg,cos_le_one θ]
  have hb : |sin θ/2| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith only [hθ.sin_nonneg,sin_le_one θ]
  unfold impulse
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith only [(mul_le_of_le_one_right (abs_nonneg _) longitudinal_op).trans ha,
    (mul_le_of_le_one_right (abs_nonneg _) lateral_op).trans hb]

end Transport
end Regularized
end Appendix

end FengWangKac.Boltzmann
