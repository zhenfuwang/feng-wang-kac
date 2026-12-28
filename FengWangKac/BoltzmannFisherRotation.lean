import FengWangKac.BoltzmannFisherWeights

/-! # Lipschitz dependence of the pair rotation score on the scattering displacement -/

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

theorem cross_bound (v w : Velocity) : ‖cross v w‖ ≤ ‖v‖*‖w‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [cross_norm_sq,mul_pow]
  exact sub_le_self _ (sq_nonneg _)

theorem difference_bound (hf : LogSlice f c C a A L) (p : Pair) :
    ‖difference f p‖ ≤ L * pairSize p * speed p := by
  have h := hf.log_linear p
  rw [logLinear,representative_sub] at h
  exact h

theorem score_increment (hf : LogControl f L) (hR : 1 ≤ R)
    (hv : v ∈ energyBall R) (hw : w ∈ energyBall R) :
    ‖logGradient f v - logGradient f w‖ ≤ L * R * ‖v-w‖ := by
  have h := hf.variation _ hR v hv w hw
  rw [representative_sub] at h
  exact h

theorem difference_increment (hf : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    ‖difference f (outgoing p σ) - difference f p‖ ≤ 2*L*pairSize p*‖shift p σ‖ := by
  have h₁ := score_increment hf.logControl (pairSize_one p) (shifted_left p σ) (pairSize_left p)
  have h₂ := score_increment hf.logControl (pairSize_one p) (shifted_right p σ) (pairSize_right p)
  rw [add_sub_cancel_left] at h₁
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at h₂
  rw [outgoing_shift,difference,difference,sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem rotation_increment (hf : LogSlice f c C a A L) (p : Pair) (σ : Direction) :
    ‖rotation f p - rotation f (outgoing p σ)‖ ≤ 4*L*pairSize p*‖shift p σ‖ := by
  have hl := hf.logControl.nonneg
  have he := pairSize_pos p
  by_cases hp : speed p = 0
  · rw [unchanged (sub_eq_zero.mp (norm_eq_zero.mp hp)),sub_self,norm_zero]
    positivity
  rw [norm_sub_rev,rotation,rotation,incoming_outgoing hp]
  have hx := cross_bound (σ:Velocity) (difference f (outgoing p σ) - difference f p)
  rw [unit_norm,one_mul] at hx
  have hy := cross_bound ((σ:Velocity) - (incoming p:Velocity)) (difference f p)
  have hz := hy.trans (mul_le_mul_of_nonneg_left (difference_bound hf p) (norm_nonneg _))
  have hs : ‖shift p σ‖ = speed p / 2 * ‖(σ:Velocity) - (incoming p:Velocity)‖ := by
    rw [shift,norm_smul,Real.norm_of_nonneg (div_nonneg (speed_nonneg p) zero_le_two)]
  rw [map_sub] at hx hz
  rw [LinearMap.sub_apply] at hz
  refine (norm_sub_le_norm_sub_add_norm_sub _ (cross (σ:Velocity) (difference f p)) _).trans
    ((add_le_add (hx.trans (difference_increment hf p σ)) hz).trans_eq ?_)
  rw [hs]
  ring

end Fisher

end FengWangKac.Boltzmann
