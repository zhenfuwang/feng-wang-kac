import FengWangKac.BoltzmannHSEanVariation

/-! # Averaging over orthogonal frames against radial velocity weights -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

theorem frame_fst (hu : ‖x‖ = ‖y‖) (F₀ : Velocity → ℝ) :
    (∫ U, F₀ (frameMap U x) ∂uniformFrame) =
      ∫ U, F₀ (frameMap U y) ∂uniformFrame :=
  frame_integral hu (rfl : ‖(0:Velocity)‖ = ‖(0:Velocity)‖)
    (by simp) (fun v _ => F₀ v)

theorem frame_int (F₀ : Velocity → ℝ) (U : Frame) :
    (∫ z, F₀ (frameMap U z)) = ∫ z, F₀ z :=
  (frameMap U).measurePreserving.integral_comp
    (frameMap U).toHomeomorph.measurableEmbedding _

theorem frame_product (hm : Measurable F₀) (hi : Integrable F₀) :
    Integrable (fun p : Frame × Velocity => F₀ (frameMap p.1 p.2))
      (uniformFrame.prod volume) := by
  refine (integrable_prod_iff (hm.comp frame_apply_continuous.measurable).aestronglyMeasurable).mpr
    ⟨ae_of_all _ fun U => ?_,?_⟩
  · exact ((frameMap U).measurePreserving.integrable_comp_emb
      (frameMap U).toHomeomorph.measurableEmbedding).mpr hi
  have hh (U : Frame) : (∫ z, ‖F₀ (frameMap U z)‖) = ∫ z, ‖F₀ z‖ :=
    frame_int (fun z => ‖F₀ z‖) U
  simp only [Function.comp_def,hh]
  exact integrable_const _

theorem radial_frame (hm : Measurable F₀) (hi : Integrable F₀) :
    (∫ z, ∫ U, F₀ (frameMap U z) ∂uniformFrame) = ∫ z, F₀ z := by
  rw [← integral_integral_swap (frame_product hm hi)]
  simp only [frame_int]
  simp

theorem scalar_frame (hm : Measurable F₀) (hh : ∀ z, |F₀ z| ≤ B) (y : Velocity) :
    (∫ z : Velocity, bump ‖z‖ * ∫ U, F₀ (frameMap U (‖z‖ • y)) ∂uniformFrame) =
      ∫ z : Velocity, bump ‖z‖ * F₀ (‖y‖ • z) := by
  have hb : Integrable (fun z : Velocity => bump ‖z‖) := by
    simpa using bump_int 0
  let Q := fun z : Velocity => bump ‖z‖ * F₀ (‖y‖ • z)
  have hQ : Measurable Q := (bump_cont.measurable.comp measurable_norm).mul
    (hm.comp (measurable_const.smul measurable_id))
  have hI : Integrable Q := by
    refine (hb.mul_const B).mono' hQ.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [show Q z = bump ‖z‖ * F₀ (‖y‖ • z) from rfl,norm_mul,Real.norm_of_nonneg
      (bump_mem _).1,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hh _) (bump_mem _).1
  refine Eq.trans ?_ (radial_frame hQ hI)
  apply integral_congr_ae
  filter_upwards with z
  rw [frame_fst (show ‖‖z‖ • y‖ = ‖‖y‖ • z‖ by simp [norm_smul,mul_comm]) F₀]
  simp only [LinearIsometryEquiv.norm_map,map_smul,integral_const_mul]

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
