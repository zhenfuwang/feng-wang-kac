import FengWangKac.BoltzmannSeedFloorOscillation

/-! # Uniform selection of a nearly full ball from mass and a translation bound -/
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
namespace Seed
open Relaxation

theorem center_local (hf : Density f) (hR : 0 < R) (hm : 0 < m) (hr : 0 < r)
    (hc : 1/2 ≤ ∫ v in closedBall (0:Velocity) R, f v)
    (hm' : π*4/3*R^3*(2*m) ≤ 1/8)
    (ht : ∀ z : Velocity, ‖z‖ ≤ 3*r → Expected volume (fun v => |f (v-z)-f v|) B) (hA : 0 < A)
    (ha : 8*(π*4/3*3^3)*B ≤ A) :
    ∃ y : Velocity, ‖y‖ ≤ R ∧ 2*m ≤ f y ∧ osc f r y ≤ A*r^3*f y := by
  have h₁ := average_local hf ht hr
  let E := closedBall (0:Velocity) R
  have h₂ : IntegrableOn (fun _ => A*r^3*(2*m)) E :=
    integrableOn_const measure_closedBall_lt_top.ne
  have h₃ := (setIntegral_le_integral (s := E) h₁.integrable
    (ae_of_all _ (fun v => integral_nonneg (fun z => abs_nonneg (f (v-z)-f v))))).trans h₁.le
  by_contra! h
  have h₄ : ∀ v ∈ E, A*r^3*f v ≤ A*r^3*(2*m) + osc f r v := by
    intro v hv
    have hv' : ‖v‖ ≤ R := by simpa [E,mem_closedBall] using hv
    rcases le_total (f v) (2*m) with hx|hx
    · exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ A*r^3)).trans
        (le_add_of_nonneg_right (integral_nonneg (fun _ => abs_nonneg _)))
    exact (h v hv' hx).le.trans (le_add_of_nonneg_left (by positivity))
  have h₅ := setIntegral_mono_on (hf.integrable.integrableOn.const_mul _)
    (h₂.add h₁.integrable.integrableOn) measurableSet_closedBall h₄
  simp only [Pi.add_apply] at h₅
  rw [integral_add h₂ h₁.integrable.integrableOn,integral_const_mul,setIntegral_const,
    smul_eq_mul,volume_velocity_ball _ hR.le] at h₅
  unfold E at h₃ h₅
  have hp : 0 < A*r^3 := by positivity
  linarith only [h₅,h₃,hp,mul_le_mul_of_nonneg_left hc hp.le,mul_le_mul_of_nonneg_left hm' hp.le,
    mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ r^3)]

theorem center (hf : Density f) (hR : 0 < R) (hm : 0 < m) (hr : 0 < r)
    (hc : 1/2 ≤ ∫ v in closedBall (0:Velocity) R, f v)
    (hm' : π*4/3*R^3*(2*m) ≤ 1/8) (hB : 0 ≤ B)
    (ht : TranslationBound f B) (hA : 0 < A)
    (ha : 8*(π*4/3*3^3)*(3*r*B) ≤ A) :
    ∃ y : Velocity, ‖y‖ ≤ R ∧ 2*m ≤ f y ∧ osc f r y ≤ A*r^3*f y := by
  refine center_local hf hR hm hr hc hm' (fun z hz => ?_) hA ha
  exact ⟨((hf.integrable.comp_sub_right z).sub' hf.integrable).abs,
    (ht z).trans (mul_le_mul_of_nonneg_right hz hB)⟩

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
