import FengWangKac.BoltzmannSchwartzWindow
import FengWangKac.BoltzmannUniformResponse
import FengWangKac.BoltzmannGainPenalty

/-! # Testing the gain against a bounded pair observable by reversal -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}
variable {curve : ℝ → Measure Velocity}
open Uniformization
variable {k₁ k₂ k₃ D₁ D₂ D₃ Q₀ P₀ γ₀ A₅ A₆ L₅ L₆ M₅ M₆ : ℝ}
variable {π₀' : Measure Pair} {m₀ : ℝ → ℝ} {S₃ S₄ : Set Pair}
variable {F₁ F₂ : Pair → ℝ} {v₁ v₂ : Velocity} {P' : Set Velocity}
variable {d₁ d₂ d₃ Q₁ Q₂ : ℝ}

theorem reversal_test (hw : W.pair.Bounded L) (hf : PositiveDensity f)
    (hm : Measurable J) (hu : ∀ p, ‖J p‖ ≤ B) :
    (∫ p, J p * averagedGain W f p) =
      meanPair (Uniformization.gain W J) (velocityLaw f) (velocityLaw f) := by
  have hi : Integrable (product f f) := hf.integrable.mul_prod hf.integrable
  have hj := hw.test_target hi hm.aestronglyMeasurable hu
  have hh : Integrable (fun z : Event => J z.1 * outgoingMass f z) W.pair.law :=
    (outgoing_int hw hf).bdd_mul (W.pair.source_meas hm.aestronglyMeasurable) ⟨B,fun _ => hu _⟩
  have he := W.pair.reverse_integral (fun p q => J p * product f f q)
  refine Eq.trans ?_ (pairReference_integral hf (Uniformization.gain W J)).symm
  rw [← (gain_weighted hh).2]
  have ho (z : Event) : outgoingMass f z = product f f (W.pair.target z) := by
    rw [Rate.pair_target]; rfl
  simp_rw [ho]
  refine he.symm.trans ?_
  rw [Jump.disintegrate hj]
  have hg (p : Pair) (σ : Direction) :
      W.pair.rate (p,σ) * (J (W.pair.target (p,σ)) * product f f p) =
        product f f p * (W (p,σ) * J (outgoing p σ)) := by
    rw [Rate.pair_target]
    change W (p,σ) * (J (outgoing p σ) * product f f p) = _
    ring
  simp only [hg,integral_const_mul,Uniformization.gain]

theorem mark_norm (D : Set Velocity) (v : Velocity) : ‖mark D v‖ ≤ 1 :=
  (Real.norm_of_nonneg (mark_nonneg _ _)).trans_le (mark_le _ _)

theorem mark_mean (hm : MeasurableSet H₁) (μ : Measure Velocity) :
    (∫ v, mark H₁ v ∂μ) = μ.real H₁ := by
  rw [mark,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]

theorem gain_mass (hw : W.pair.Bounded L) (hf : PositiveDensity f)
    (hm : MeasurableSet A₁) :
    (∫ p in A₁, averagedGain W f p) =
      meanPair (Uniformization.gain W (A₁.indicator (fun _ => 1)))
        (velocityLaw f) (velocityLaw f) := by
  have hu (p : Pair) : ‖A₁.indicator (fun _ => (1:ℝ)) p‖ ≤ 1 := by
    by_cases hp : p ∈ A₁ <;> simp [hp]
  rw [← reversal_test hw hf (measurable_const.indicator hm) hu,← integral_indicator hm]
  simp only [← Set.indicator_mul_left,one_mul]

theorem marginal_mass (hw : W.pair.Bounded L) (hf : PositiveDensity f)
    (hm : MeasurableSet H₁) :
    (∫ v in H₁, gainMarginal W f v) =
      meanPair (Uniformization.gain W (fun p => mark H₁ p.1))
        (velocityLaw f) (velocityLaw f) := by
  have hi : Integrable (fun p : Pair => mark H₁ p.1 * averagedGain W f p) :=
    (averagedGain_integrable hw hf).bdd_mul
      ((mark_meas hm).comp measurable_fst).aestronglyMeasurable ⟨1,fun _ => mark_norm _ _⟩
  rw [← reversal_test hw hf (J := fun p => mark H₁ p.1) ((mark_meas hm).comp measurable_fst)
    (fun _ => mark_norm _ _),← integral_indicator hm]
  refine Eq.trans ?_ (integral_prod _ hi).symm
  simp only [integral_const_mul,mark]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  by_cases hv : v ∈ H₁ <;> simp [hv,gainMarginal]

end Packets

end FengWangKac.Boltzmann
