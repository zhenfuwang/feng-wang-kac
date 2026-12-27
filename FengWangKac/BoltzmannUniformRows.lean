import FengWangKac.BoltzmannUniformPair

/-! # Uniform row bounds and exchange of the two endpoints -/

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

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

open Packets

theorem Clock.first_bound (h : Clock W L) (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ 1)
    (p : Pair) : ‖firstDrift W ψ p‖ ≤ 2*L :=
  (h.generator_bound (hm.comp measurable_fst) (fun _ => hu _) p).trans_eq (mul_one _)

theorem Clock.both_bound (h : Clock W L) (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ 1)
    (p : Pair) : ‖both W ψ p‖ ≤ 2*L := by
  rw [both,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (h.first_bound hm hu p) (h.first_bound hm hu p.swap))) (by norm_num)).trans_eq ?_
  ring

theorem Clock.both_rows (h : Clock W L) [IsProbabilityMeasure μ]
    (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ 1) : Rows (both W ψ) μ (2*L) := by
  refine ⟨both_meas W hm,fun v => ?_⟩
  exact (Expected.const μ (2*L)).mono ((both_meas W hm).comp measurable_prodMk_left).norm
    (fun _ => norm_nonneg _) (fun _ => h.both_bound hm hu _)

theorem Clock.mean_both (h : Clock W L) [IsProbabilityMeasure μ]
    (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ 1) :
    meanPair (both W ψ) μ μ = drift W ψ μ := by
  have hi : Integrable (firstDrift W ψ) (μ.prod μ) :=
    Integrable.of_bound (firstDrift_meas W hm).aestronglyMeasurable _
      (ae_of_all _ (h.first_bound hm hu))
  have hj : Integrable (fun p => firstDrift W ψ p.swap) (μ.prod μ) :=
    Integrable.of_bound ((firstDrift_meas W hm).comp measurable_swap).aestronglyMeasurable _
      (ae_of_all _ (fun p => h.first_bound hm hu p.swap))
  unfold meanPair both
  rw [integral_const_mul,integral_add hi hj,integral_prod_swap]
  change 1/2 * (drift W ψ μ + drift W ψ μ) = drift W ψ μ
  ring

theorem Clock.above_drift (h : Clock W L) [IsProbabilityMeasure μ]
    (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ 1) :
    drift W ψ μ ≤ meanPair (above (both W ψ)) μ μ := by
  have hr := h.both_rows (μ := μ) hm hu
  rw [← h.mean_both hm hu]
  exact integral_mono hr.integrable (hr.above le_rfl).integrable (fun p => le_max_left _ _)

end Uniformization

end FengWangKac.Boltzmann
