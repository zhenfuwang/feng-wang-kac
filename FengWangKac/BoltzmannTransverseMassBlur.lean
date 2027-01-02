import FengWangKac.BoltzmannTransverseMassSquare
import FengWangKac.BoltzmannFocusNear

/-! # Spatial averaging of local velocity masses -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

def blur (f : Velocity → ℝ) (x : Velocity) (r : ℝ) (z : Velocity) :=
  ∫ v in closedBall (x-z) (r/2), f v

theorem blur_meas (hf : Density f) (x : Velocity) (r : ℝ) :
    Measurable (blur f x r) := by
  have hm : Measurable (fun p : Velocity × Velocity =>
      (closedBall (x-p.1) (r/2)).indicator f p.2) := by
    simp only [indicator,mem_closedBall]
    exact Measurable.ite (measurableSet_le
      (measurable_snd.dist (measurable_const.sub measurable_fst)) measurable_const)
      (hf.measurable.comp measurable_snd) measurable_const
  unfold blur
  simp_rw [← integral_indicator measurableSet_closedBall]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem blur_mem (hf : Density f) (x : Velocity) (r : ℝ) (z : Velocity) :
    blur f x r z ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg hf.nonneg,
    (setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans_eq hf.mass⟩

def overlap (Ω : Set Velocity) (x : Velocity) (r : ℝ) (v : Velocity) :=
  volume.real (Ω ∩ closedBall (x-v) (r/2))

theorem smear (hf : Density f) (hΩ : volume Ω ≠ ⊤) (x : Velocity) (r : ℝ) :
    Integrable (fun v => overlap Ω x r v * f v) ∧
    (∫ z in Ω, blur f x r z) = ∫ v, overlap Ω x r v * f v := by
  let F := fun z v => (closedBall (x-z) (r/2)).indicator f v
  have hm : Measurable (Function.uncurry F) := by
    change Measurable (fun p : Velocity × Velocity =>
      (closedBall (x-p.1) (r/2)).indicator f p.2)
    simp only [indicator,mem_closedBall]
    exact Measurable.ite (measurableSet_le
      (measurable_snd.dist (measurable_const.sub measurable_fst)) measurable_const)
      (hf.measurable.comp measurable_snd) measurable_const
  have h : Integrable (fun _ => (1:ℝ)) (volume.restrict Ω) := integrableOn_const hΩ
  have hi : Integrable (Function.uncurry F) ((volume.restrict Ω).prod volume) := by
    refine (h.mul_prod hf.integrable).mono' hm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    change ‖(closedBall _ _).indicator f p.2‖ ≤ 1 * f p.2
    rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ => hf.nonneg _) _),one_mul]
    exact indicator_le_self' (fun _ _ => hf.nonneg _) _
  have hh (v) : (∫ z in Ω, F z v) = overlap Ω x r v * f v := by
    have he : (fun z => F z v) = (closedBall (x-v) (r/2)).indicator (fun _ => f v) := by
      ext z
      simp only [F,indicator,mem_closedBall,dist_eq_norm,
        show v - (x-z) = z - (x-v) by abel]
    rw [he,setIntegral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,overlap]
  refine ⟨hi.integral_prod_right.congr (ae_of_all _ hh),?_⟩
  have he (z) : (∫ v, F z v) = blur f x r z := integral_indicator measurableSet_closedBall
  have heq := integral_integral_swap (f := F) hi
  simpa only [he,hh] using heq

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
