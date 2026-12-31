import FengWangKac.BoltzmannPowerWeightEnergy

/-! # Polynomial test functions for Fisher production -/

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
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable (j₀ : ℕ)

theorem weight_eval_measurable {φ : Velocity → Velocity} (hφ : Measurable φ) :
    Measurable (fun v => fderiv ℝ (weight j₀) v (φ v)) :=
  ((continuous_fst.clm_apply continuous_snd) :
    Continuous (fun z : (Velocity →L[ℝ] ℝ) × Velocity => z.1 z.2)).measurable.comp
      ((weight_derivative_continuous j₀).measurable.prodMk hφ)

structure GrowthTest (ψ : Velocity → ℝ) (K : ℝ) : Prop where
  measurable : Measurable ψ
  nonneg : 0 ≤ K
  bound : ∀ v, ‖ψ v‖ ≤ K * (envelope j₀) v

variable {j₀} in
theorem GrowthTest.majorant {ψ : Velocity → ℝ} {z : ℝ} (h : (GrowthTest j₀) ψ K)
    (hz : ‖z‖ ≤ B) : ‖ψ v * z‖ ≤ K * ((envelope j₀) v * B) := by
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul (h.bound _) hz (norm_nonneg _) (mul_nonneg h.nonneg ((envelope_pos j₀) _).le)

variable {j₀} in
theorem GrowthTest.integrable {ψ : Velocity → ℝ} (h : (GrowthTest j₀) ψ K) (hg : Measurable g)
    (ha : 0 < a) (hb : ∀ v, ‖g v‖ ≤ bell C a v) :
    Integrable (fun v => ψ v * g v) :=
  (((envelope_bell j₀) ha C).const_mul K).mono' (h.measurable.mul hg).aestronglyMeasurable
    (ae_of_all _ fun v => h.majorant (hb v))

theorem weight_eval_bound {φ : Velocity → Velocity} (hm : Measurable φ) (hK : 0 ≤ K)
    (hb : ∀ v, ‖φ v‖ ≤ K * linearEnergy v) :
    (GrowthTest j₀) (fun v => fderiv ℝ (weight j₀) v (φ v)) ((2*(degree j₀))*K) := by
  have hd := (degree_pos j₀)
  refine ⟨(weight_eval_measurable j₀) hm,by positivity,fun v => ?_⟩
  refine ((fderiv ℝ (weight j₀) v).le_opNorm (φ v)).trans
    ((mul_le_mul ((weight_norm j₀) _) (hb _) (norm_nonneg _) (mul_pos (by positivity) ((weight_pos j₀) v)).le).trans_eq ?_)
  unfold envelope
  ring

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
