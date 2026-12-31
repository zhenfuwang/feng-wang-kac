import FengWangKac.BoltzmannHSEckError

/-! # Averaging a translated sample over all impact radii below the cutoff -/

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

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ : ℝ}
open Fisher.LocalCap
namespace Frozen

variable {F₀ : Velocity → ℝ} {U : Frame}
def cutoff (X d : ℝ) : ℝ := if d ≤ 8*X then 1 else 0

theorem cutoff_nn (X d : ℝ) : 0 ≤ cutoff X d := by unfold cutoff; split <;> norm_num

theorem cutoff_meas (X : ℝ) : Measurable (cutoff X) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const

theorem cutoff_int (X : ℝ) : Integrable (fun z : Velocity => cutoff X ‖z‖) := by
  have hi : IntegrableOn (fun _ => (1:ℝ)) (closedBall (0:Velocity) (8*X)) :=
    integrableOn_const measure_closedBall_lt_top.ne
  refine (hi.integrable_indicator measurableSet_closedBall).congr (ae_of_all _ fun z => ?_)
  simp only [indicator,mem_closedBall,dist_zero_right,cutoff]

theorem scalar (hm : Measurable F₀) (hh : ∀ z, |F₀ z| ≤ B) (X : ℝ) (y : Velocity) :
    (∫ z : Velocity, cutoff X ‖z‖ * ∫ U, F₀ (frameMap U (‖z‖ • y)) ∂uniformFrame) =
      ∫ z : Velocity, cutoff X ‖z‖ * F₀ (‖y‖ • z) := by
  let Q := fun z : Velocity => cutoff X ‖z‖ * F₀ (‖y‖ • z)
  have hQ : Measurable Q := ((cutoff_meas X).comp measurable_norm).mul
    (hm.comp (measurable_const.smul measurable_id))
  have hI : Integrable Q := by
    refine ((cutoff_int X).mul_const B).mono' hQ.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [show Q z = cutoff X ‖z‖ * F₀ (‖y‖ • z) from rfl,norm_mul,Real.norm_of_nonneg
      (cutoff_nn _ _),Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hh _) (cutoff_nn _ _)
  refine Eq.trans ?_ (radial_frame hQ hI)
  apply integral_congr_ae
  filter_upwards with z
  rw [frame_fst (show ‖‖z‖ • y‖ = ‖‖y‖ • z‖ by simp [norm_smul,mul_comm]) F₀]
  simp only [LinearIsometryEquiv.norm_map,map_smul,integral_const_mul]

def disk (X : ℝ) (F₀ : Velocity → ℝ) (t : ℝ) :=
  ∫ z : Velocity, cutoff X ‖z‖ * F₀ (t • z)

theorem disk_meas (hm : Measurable F₀) (X : ℝ) : Measurable (disk X F₀) := by
  have hh : Measurable (fun p : ℝ × Velocity => cutoff X ‖p.2‖ * F₀ (p.1 • p.2)) :=
    ((cutoff_meas X).comp measurable_snd.norm).mul (hm.comp (measurable_fst.smul measurable_snd))
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem orbit_disk (hb : Charges b ν₀ G) (hs : 0 < s)
    (hm : Measurable F₀) (hh : ∀ z, |F₀ z| ≤ B) (X : ℝ) :
    (∫ z : Velocity, cutoff X ‖z‖ * ∫ σ, ribbon b pole s σ * orbit F₀ z σ ∂surface) =
      ∫ σ, ribbon b pole s σ * disk X F₀ ‖arm σ‖ ∂surface := by
  have h₁ := ((cutoff_int X).mul_const B).mul_prod (ribbon_bound hb pole hs).integrable
  have hi : Integrable (fun p : Velocity × Direction =>
      cutoff X ‖p.1‖ * (ribbon b pole s p.2 * orbit F₀ p.1 p.2))
      (volume.prod surface) := by
    refine h₁.mono' (((cutoff_meas X).comp measurable_fst.norm).mul
      (((ribbon_meas b pole s).comp measurable_snd).mul (orbit_meas hm))).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (cutoff_nn _ _),
      Real.norm_of_nonneg (ribbon_nn _ _ _ _),Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (orbit_abs hh p.1 p.2) (ribbon_nn _ _ _ _)) (cutoff_nn _ _)).trans_eq (by ring)
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with σ
  simp_rw [mul_left_comm (cutoff X _) (ribbon _ _ _ _),integral_const_mul]
  exact congrArg (ribbon b pole s σ * ·) (scalar hm hh X (arm σ))

end Frozen
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
