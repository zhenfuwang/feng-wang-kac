import FengWangKac.BoltzmannCriticalTracePressure

/-! # Estimating pressure by the sum of normalized cap masses -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato
open LocalMass.Kato.InteriorTrace
open MassTime (radius_pos radius_one twice)
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

def initialSum (W : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, W i

theorem initialSum_nn (hw : ∀ n, 0 ≤ W₂ n) (n : ℕ) : 0 ≤ initialSum W₂ n :=
  Finset.sum_nonneg fun i _ => hw i

theorem initialSum_mono (hw : ∀ n, 0 ≤ W₂ n) : Monotone (initialSum W₂) := by
  intro i n hi
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hi) (fun j _ _ => hw j)

def totalBound (κ : ℝ) (W : ℕ → ℝ) (i : ℕ) :=
  1 + 128*2^κ*initialSum W i

theorem totalBound_one (κ : ℝ) (hw : ∀ n, 0 ≤ W₂ n) (i : ℕ) :
    1 ≤ totalBound κ W₂ i :=
  le_add_of_nonneg_right (mul_nonneg (by positivity) (initialSum_nn hw i))

theorem totalBound_mono (κ : ℝ) (hw : ∀ n, 0 ≤ W₂ n) : Monotone (totalBound κ W₂) :=
  fun _ _ hi => add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (initialSum_mono hw hi) (by positivity))

theorem pressure_sum (hf : Density f) (hk : 0 < κ)
    (hh : ∀ i, Light f (MassTime.radius i) κ (W₂ i) n) (i : ℕ) :
    Budget f (MassTime.radius i) κ (totalBound κ W₂ i) := by
  induction i with
  | zero =>
    intro x
    simpa [MassTime.radius,totalBound,initialSum] using pressure_one hf hk x
  | succ i ih =>
    intro x
    have hr := radius_pos (i+1)
    have ha := increment hf hk hr x
    rw [twice] at ha
    refine ha.trans ((add_le_add (ih x) (mul_le_mul_of_nonneg_left
      (from_light hf (radius_pos i) (hh i) x) (by positivity))).trans_eq ?_)
    rw [totalBound,totalBound,initialSum,initialSum,Finset.sum_range_succ,
      ← twice i,Real.mul_rpow (by norm_num) hr.le,Real.rpow_neg hr.le]
    have hp := Real.rpow_pos_of_pos hr κ
    field_simp
    ring

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
