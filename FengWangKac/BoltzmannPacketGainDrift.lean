import FengWangKac.BoltzmannPacketCloseGain

/-! # Bounding a gain marginal by the drift of its indicator and the loss mass -/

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

theorem gain_drift (hw : W.pair.Bounded L) (hm : MeasurableSet H₁) (p : Pair) :
    Uniformization.gain W (fun q => mark H₁ q.1) p ≤
      firstDrift W (mark H₁) p + L*mark H₁ p.1 := by
  have hi : Integrable (fun σ => W (p,σ)) surface := hw.integrable p
  have hj := (clock_of_bound hw).gain_integrable
    ((mark_meas hm).comp measurable_fst) (fun _ => mark_norm _ _) p
  simp only [Function.comp_apply] at hj
  rw [firstDrift_eq]
  simp only [mul_sub]
  rw [integral_sub hj (hi.mul_const _),integral_mul_const]
  have hl := mul_le_mul_of_nonneg_right (hw.bound p) (mark_nonneg H₁ p.1)
  change (∫ σ, W (p,σ) ∂surface)*mark H₁ p.1 ≤ _ at hl
  unfold Uniformization.gain
  linarith

theorem marginal_drift (hw : W.pair.Bounded L) (hf : PositiveDensity f)
    (hm : MeasurableSet H₁) :
    (∫ v in H₁, gainMarginal W f v) ≤
      Uniformization.drift W (mark H₁) (velocityLaw f) + L*(velocityLaw f).real H₁ := by
  haveI := velocityLaw_prob hf
  have hi : Integrable (firstDrift W (mark H₁)) ((velocityLaw f).prod (velocityLaw f)) :=
    Integrable.of_bound (firstDrift_meas W (mark_meas hm)).aestronglyMeasurable _
      (ae_of_all _ ((clock_of_bound hw).first_bound (mark_meas hm) (mark_norm _)))
  have hj : Integrable (mark H₁) (velocityLaw f) :=
    Integrable.of_bound (mark_meas hm).aestronglyMeasurable 1 (ae_of_all _ (mark_norm _))
  rw [marginal_mass hw hf hm,meanPair]
  refine (integral_mono (marked_gain_int hw ((mark_meas hm).comp measurable_fst)
    (fun _ => mark_norm _ _)) (hi.add ((hj.comp_fst _).const_mul L)) (gain_drift hw hm)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi ((hj.comp_fst _).const_mul L),integral_const_mul,integral_fun_fst,
    measureReal_univ_eq_one,one_smul,mark_mean hm]
  rfl

theorem compare_marginal (hw : Clock W L) (hf : PositiveDensity f) [IsProbabilityMeasure μ]
    (he : Close (velocityLaw f) μ r) (hm : MeasurableSet H₁) :
    (∫ v in H₁, gainMarginal W f v) ≤
      meanPair (above (both W (mark H₁))) μ μ + 2*(2*L)*r + L*(velocityLaw f).real H₁ := by
  haveI := velocityLaw_prob hf
  refine (marginal_drift hw.bounded hf hm).trans (add_le_add_right ?_ _)
  have h := he.square (both_swap W (mark H₁))
    (hw.both_rows (mark_meas hm) (mark_norm _)) (hw.both_rows (mark_meas hm) (mark_norm _))
  rw [hw.mean_both (mark_meas hm) (mark_norm _),hw.mean_both (mark_meas hm) (mark_norm _)] at h
  linarith [(abs_le.mp h).2,hw.above_drift (μ := μ) (mark_meas hm) (mark_norm _)]

end Packets

end FengWangKac.Boltzmann
