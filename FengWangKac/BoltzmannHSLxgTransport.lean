import FengWangKac.BoltzmannHSLxgTotal

/-! # Transfer of the total variance along the conservative particle dynamics -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Late

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

open JointEntropyPair Sharp Sums InformationTheory LongTime KacFisherPropagation
open ParticleFI ParticleFI.Marginal Continuation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {m : ℕ} {j₁ : Fin n} {i₁ i₂ : Fin m}
variable {ξ₀ : Velocity} {h₁ h₂ g₁ g₂ : Velocity → ℝ}
variable {M₀ M₁ M₂ K₁ K₂ δ₀ c₀ a₀ B : ℝ}
variable {L₁ L₂ : Configuration n → ℝ}
variable {V₁ V₂ : Configuration m}
variable {V₃ : Fin n → Configuration n → ℝ}
variable {μ : Measure (Configuration n)}
variable {q₁ q₂ : Pair → ℝ}

variable {hf : PositiveDensity f₀}
variable {H₀ : Configuration n → ℝ}

variable {φ₀ ψ₀ : Velocity → ℝ}

open Sharp.Rosenthal

theorem total_variance (h : LogSlice f₀ c C₀ a A₀ L) (hp : QuadraticTest φ₀ B)
    (ht : TotalTest φ₀) (hF : ParticleLaw f₀ M₁ a₀ F) :
    Expected (ParticleFisher.law F)
      (fun V => ((∑ i, φ₀ (V i)) - n * testCenter φ₀ f₀)^2)
      (n * ∫ v, (φ₀ v - testCenter φ₀ f₀)^2 ∂velocityLaw f₀) := by
  obtain ⟨G,hm,hG⟩ := ht
  let H p := (G p - n * testCenter φ₀ f₀)^2
  have hH : Measurable H := (hm.sub measurable_const).pow_const _
  have hi := total_iid h hp n
  simp only [hG n] at hi ⊢
  let q := tensorDensity (N := n) f₀
  have he : (ParticleFisher.law F).map momentumEnergy =
      (ParticleFisher.law q).map momentumEnergy := hF.joint
  have hc := (contDiff_momentumEnergy (N := n)).continuous.measurable
  have hu : Integrable H ((ParticleFisher.law F).map momentumEnergy) := by
    rw [he,integrable_map_measure hH.aestronglyMeasurable hc.aemeasurable]
    exact hi.integrable
  have hv : (∫ V, H (momentumEnergy V) ∂ParticleFisher.law F) =
      ∫ V, H (momentumEnergy V) ∂ParticleFisher.law q := by
    rw [← integral_map hc.aemeasurable hH.aestronglyMeasurable,he,
      integral_map hc.aemeasurable hH.aestronglyMeasurable]
  exact ⟨(integrable_map_measure hH.aestronglyMeasurable hc.aemeasurable).mp hu,
    hv.trans_le hi.le⟩

theorem total_error (h : LogSlice f₀ c C₀ a A₀ L) (hp : QuadraticTest φ₀ B)
    (ht : TotalTest φ₀) (hF : ParticleLaw f₀ M₁ a₀ F) (hn : 0 < (n:ℝ)) (hε : 0 < ε) :
    Expected (ParticleFisher.law F)
      (fun V => |sampleMean φ₀ V - testCenter φ₀ f₀|)
      (ε + ((∫ v, (φ₀ v - testCenter φ₀ f₀)^2 ∂velocityLaw f₀) / ε) / n) := by
  haveI := particle_law_probability hF.integrable (hF.bounds.mono fun _ h => h.1) hF.mass
  have hh := total_variance h hp ht hF
  have hu := (Expected.const (ParticleFisher.law F) ε).add
    (hh.scale (show 0 ≤ (ε * (n:ℝ)^2)⁻¹ by positivity))
  refine (hu.trans (le_of_eq (by field_simp))).mono
    (((sampleMean_meas hp.measurable n).sub measurable_const).abs) (fun _ => abs_nonneg _) ?_
  intro V
  let u := (∑ i, φ₀ (V i)) - n * testCenter φ₀ f₀
  have he : sampleMean φ₀ V - testCenter φ₀ f₀ = u / n := by
    unfold u
    rw [sampleMean,sub_div,mul_div_cancel_left₀ _ hn.ne']
  rw [he,abs_div,abs_of_pos hn,← sub_le_iff_le_add',le_inv_mul_iff₀ (by positivity)]
  change ε*n^2 * (|u| / n - ε) ≤ u ^ 2
  field_simp
  nlinarith only [sq_nonneg (|u|-ε*n),sq_abs u,sq_nonneg (ε*n),
    mul_nonneg (abs_nonneg u) (mul_pos hε hn).le]

end Late
end FengWangKac.Boltzmann
