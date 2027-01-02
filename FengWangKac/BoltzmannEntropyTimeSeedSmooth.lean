import FengWangKac.BoltzmannEntropyTimeSeedChange
import FengWangKac.BoltzmannRelaxationCompact

/-! # Common Gaussian approximation on entropy production sublevels -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace EntropySeed
open Relaxation EntropyCompact Comparison
open Appendix.ClassicalUpgrade Fluctuation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

theorem crude (hf : PositiveDensity f) (z : Velocity) :
    Expected volume (fun v => |f (v-z)-f v|) 2 := by
  have hi := hf.integrable.comp_sub_right z
  refine ⟨(hi.sub hf.integrable).abs,?_⟩
  have hh : Integrable (fun v => f (v-z)+f v) := hi.add hf.integrable
  refine (integral_mono (hi.sub hf.integrable).abs hh (fun v => ?_)).trans ?_
  · simp only [Pi.sub_apply]
    exact abs_le.mpr ⟨by linarith only [hf.pos (v-z)],by linarith only [hf.pos v]⟩
  rw [integral_add hi hf.integrable,integral_sub_right_eq_self,hf.mass]
  norm_num

theorem smooth (hb : PowerAngles b β ν₀ (π/2) l D) (J K : ℝ)
    (hM : 0 < M) (hε : 0 < ε) :
    ∃ d > (0:ℝ), ∀ ⦃f : Velocity → ℝ⦄ ⦃γ c C a A L : ℝ⦄,
      LogSlice f c C a A L → VerySoft γ → (∀ v, f v ≤ M) → Relaxation.moment 4 f ≤ J →
      dissipationRate b γ f ≤ K → Expected volume (fun v => |blur d f v - f v|) ε := by
  obtain ⟨r,hr,h⟩ := EntropyCompact.translation hb J K hM (half_pos hε)
  obtain ⟨ρ,hρ,hρ'⟩ := choose_length (4/r) (half_pos hε)
  let d := ρ^2
  have hd : 0 < d := pow_pos hρ _
  refine ⟨d,hd,?_⟩
  intro f γ c C a A L hf hγ hu hj hk
  have hq := (Expected.const (thermalLaw hd) (ε/2)).add
    ((noise_bound hd).scale (by positivity : 0 ≤ 2/r))
  have he : ε/2 + 2/r*(2*√d) ≤ ε := by
    rw [show √d = ρ from Real.sqrt_sq hρ.le]
    rw [show 2/r*(2*ρ) = 4/r*ρ by ring]
    linarith only [hρ']
  have hm := hf.continuous
  refine ⟨((blur_density hf.density hd).integrable.sub hf.density.integrable).abs,?_⟩
  refine Relaxation.average_bound (P := fun z v => |f (v-z)-f v|)
    (Continuous.measurable (by unfold Function.uncurry; fun_prop))
    (fun _ _ => abs_nonneg _) (fun z => ?_) (hq.trans he)
    (fun _ => abs_nonneg _) (noise_error hf.density hd)
  rcases le_total ‖z‖ r with hz|hz
  · exact (h hf hγ hu hj hk z hz).trans (le_add_of_nonneg_right (by positivity))
  exact (crude hf.density z).trans (le_add_of_nonneg_of_le (half_pos hε).le
    (by simpa only [div_mul_cancel₀ _ hr.ne'] using
      mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2/r)))

end EntropySeed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
