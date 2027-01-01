import FengWangKac.BoltzmannLogMorreyChaos
import FengWangKac.BoltzmannMorreyAbsorption

/-! # Extract a bounded partner density without estimates on the cubic norm -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SharpCooling
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
open Morrey Relaxation Frozen.Portion
variable {X₁ Z₁ U₂ N₁ B₁ B₂ M₁ M₀ a₁ a₂ C₁ c₁ L₁ c₂ T₁ D₂ τ₁ η₂ ε₂ : ℝ}
variable {q₀ q₁ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}

def amount (c₀ : ℝ) := π*4/3*(1/2:ℝ)^3/2 * min c₀ 1

theorem amount_pos (hc : 0 < c₀) : 0 < amount c₀ := by
  have h := lt_min hc zero_lt_one
  unfold amount
  positivity

structure Reserve (f : Velocity → ℝ) (m R : ℝ) : Prop where
  radius : 0 < R
  floor : 0 < m
  portion : ∃ g : Velocity → ℝ, Measurable g ∧ Integrable g ∧ m ≤ (∫ v, g v) ∧
    (∀ v, 0 ≤ g v) ∧ (∀ v, g v ≤ f v) ∧ (∀ v, g v ≤ 1) ∧
    (∀ v, 0 < g v → bracket v ≤ R)

theorem reserve (hf : Density f) (hc : 0 < c₀) (hh : Reservoir f c₀) :
    Reserve f (amount c₀) 12 := by
  let E := good f c₀ 0
  have hm : MeasurableSet E := good_meas hf _ _
  have hp := lt_min hc zero_lt_one
  refine ⟨by norm_num,amount_pos hc,E.indicator (fun _ => min c₀ 1),
    measurable_const.indicator hm,?_,?_,?_,?_,?_,?_⟩
  · exact (integrableOn_const (measure_ne_top_of_subset inter_subset_left
      (measure_closedBall_lt_top (x := Frozen.center 0) (r := 1/2)).ne)).integrable_indicator hm
  · rw [integral_indicator hm,setIntegral_const,smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hh 0) hp.le
  · exact fun v => indicator_nonneg (fun _ _ => hp.le) _
  · intro v
    by_cases h : v ∈ E
    · rw [indicator_of_mem h]
      exact (min_le_left _ _).trans h.2
    rw [indicator_of_notMem h]
    exact hf.nonneg v
  · intro v
    by_cases h : v ∈ E
    · rw [indicator_of_mem h]
      exact min_le_right _ _
    rw [indicator_of_notMem h]
    exact zero_le_one
  intro v hv
  have he : v ∈ E := by
    by_contra h
    rwa [indicator_of_notMem h,lt_self_iff_false] at hv
  have h := (background_geometry he.1).1
  nlinarith [bracket_sq v,norm_nonneg v]

end SharpCooling
end FengWangKac.Boltzmann.Continuation.Viscosity
