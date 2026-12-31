import FengWangKac.BoltzmannRadialTraceMean

/-! # A quadratic estimate uniform over the positions of the endpoints -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

theorem integrated_power (hb : PowerAngles b β ν₀ (π/2) l D) (ha : ν₀ < A) :
    (∫⁻ θ, ENNReal.ofReal (θ^A) ∂angleMeasure b) = ENNReal.ofReal (angleMoment b A) := by
  rw [angleMeasure_lintegral b (power_meas _),angleMoment,
    ofReal_integral_eq_lintegral_ofReal (hb.power_integrable ha pole)
      (ae_of_all _ fun _ => powerWeight_nonneg _ _ _)]
  simp only [powerWeight,ENNReal.ofReal_mul (b.nonneg _)]

theorem jump_meas (hf : Measurable f) (S : Shell) :
    Measurable (shellJump f S) := by
  have hp : Measurable (product f f) := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have hm : Measurable (shellRoot f S) := (hp.comp (dir_cont S).measurable).sqrt
  exact ((hm.comp measurable_fst).sub (hm.comp measurable_snd)).pow_const (2:ℕ)

def turnPrice (b : Angular) (A : ℝ) := π^2 * angleMoment b A

theorem turn_nn (b : Angular) (A : ℝ) : 0 ≤ turnPrice b A :=
  mul_nonneg (sq_nonneg _) (angleMoment_nonneg _ _)

theorem arc_jump (hf : LogSlice f c C a A L) (S : Shell)
    (hb : PowerAngles b β ν₀ (π/2) l D) (ha : ν₀ < α) (h : s < t) :
    surface univ * (∫⁻ z, ENNReal.ofReal (shellJump f S (edge s t z)) ∂arcLaw b α) ≤
      ENNReal.ofReal (turnPrice b α*(t-s)^2*(S.2:ℝ)) * shellAction f S := by
  have hm := jump_meas hf.continuous.measurable S
  have hd : 0 < t-s := sub_pos.mpr h
  have hp : 0 < (S.2:ℝ) := S.2.property
  have h₀ := angleMoment_nonneg b α
  have hx : ENNReal.ofReal (turnPrice b α*(t-s)^2*(S.2:ℝ)) =
      ENNReal.ofReal (angleMoment b α) * ENNReal.ofReal (π^2*(t-s)^2*(S.2:ℝ)) := by
    rw [← ENNReal.ofReal_mul h₀]
    congr 1
    unfold turnPrice
    ring
  rw [arc_integral b α (show Measurable (fun z => ENNReal.ofReal (shellJump f S (edge s t z)))
      from (hm.comp (edge_meas s t)).ennreal_ofReal),
    ← lintegral_const_mul' _ _ (measure_ne_top _ _),hx,mul_assoc,← integrated_power hb ha,
    ← lintegral_mul_const _ (power_meas _)]
  apply lintegral_mono_ae
  filter_upwards [angleMeasure_range hb.folded] with θ hθ
  rw [mul_left_comm (surface univ)]
  refine mul_le_mul_left' ?_ _
  have he := edge_mean s t θ (fun p => ENNReal.ofReal (shellJump f S p))
  rw [he]
  refine (jump_mean hf S (mul_pos hd hθ.1)).trans (mul_le_mul_right' ?_ _)
  apply ENNReal.ofReal_le_ofReal
  have hh := pow_le_pow_left₀ (mul_nonneg hd.le hθ.1.le)
    (mul_le_mul_of_nonneg_left hθ.2 hd.le) 2
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh
    (by norm_num : (0:ℝ) ≤ 4)) hp.le).trans_eq (by ring)

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
