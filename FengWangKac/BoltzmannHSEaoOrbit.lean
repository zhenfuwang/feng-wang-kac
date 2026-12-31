import FengWangKac.BoltzmannHSEaoArm

/-! # Two orders of integration for the reserved displacement law -/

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

def orbit (F₀ : Velocity → ℝ) (z : Velocity) (σ : Direction) :=
  ∫ U, F₀ (frameMap U (‖z‖ • arm σ)) ∂uniformFrame

theorem orbit_abs (hh : ∀ z, |F₀ z| ≤ B) (z : Velocity) (σ : Direction) :
    |orbit F₀ z σ| ≤ B := by
  exact (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (integrable_const B)
    (ae_of_all _ fun _ => hh _))).trans_eq (by simp)

theorem orbit_meas (hm : Measurable F₀) : Measurable (Function.uncurry (orbit F₀)) := by
  have hc : Continuous (fun p : (Velocity × Direction) × Frame =>
      frameMap p.2 (‖p.1.1‖ • arm p.1.2)) :=
    frame_apply_continuous.comp (continuous_snd.prodMk
      ((continuous_fst.fst.norm).smul (arm_cont.comp continuous_fst.snd)))
  exact (hm.comp hc.measurable).stronglyMeasurable.integral_prod_right'.measurable

theorem orbit_radial (hb : Charges b ν₀ G) (hs : 0 < s)
    (hm : Measurable F₀) (hh : ∀ z, |F₀ z| ≤ B) (z : Velocity) :
    (∫ U, ∫ σ, ribbon b pole s σ * F₀ (frameMap U (‖z‖ • arm σ)) ∂surface ∂uniformFrame) =
      ∫ σ, ribbon b pole s σ * orbit F₀ z σ ∂surface := by
  have hc : Continuous (fun p : Frame × Direction => frameMap p.1 (‖z‖ • arm p.2)) :=
    frame_apply_continuous.comp (continuous_fst.prodMk
      (continuous_const.smul (arm_cont.comp continuous_snd)))
  have h₁ := (integrable_const (μ := uniformFrame) B).mul_prod
    (ribbon_bound hb pole hs).integrable
  have hi : Integrable (fun p : Frame × Direction =>
      ribbon b pole s p.2 * F₀ (frameMap p.1 (‖z‖ • arm p.2)))
      (uniformFrame.prod surface) := by
    refine h₁.mono' (((ribbon_meas b pole s).comp measurable_snd).mul
      (hm.comp hc.measurable)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [norm_mul,Real.norm_of_nonneg (ribbon_nn _ _ _ _),Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hh _) (ribbon_nn _ _ _ _)).trans_eq (mul_comm _ _)
  rw [integral_integral_swap hi]
  simp only [orbit,integral_const_mul]

def ringValue (F₀ : Velocity → ℝ) (t : ℝ) :=
  ∫ z : Velocity, bump ‖z‖ * F₀ (t • z)

theorem orbit_average (hb : Charges b ν₀ G) (hs : 0 < s)
    (hm : Measurable F₀) (hh : ∀ z, |F₀ z| ≤ B) :
    (∫ z : Velocity, bump ‖z‖ * ∫ σ, ribbon b pole s σ * orbit F₀ z σ ∂surface) =
      ∫ σ, ribbon b pole s σ * ringValue F₀ ‖arm σ‖ ∂surface := by
  have h₀ : Integrable (fun z : Velocity => bump ‖z‖) := by simpa using bump_int 0
  have h₁ := (h₀.mul_const B).mul_prod (ribbon_bound hb pole hs).integrable
  have hi : Integrable (fun p : Velocity × Direction =>
      bump ‖p.1‖ * (ribbon b pole s p.2 * orbit F₀ p.1 p.2))
      (volume.prod surface) := by
    refine h₁.mono' ((bump_cont.measurable.comp measurable_fst.norm).mul
      (((ribbon_meas b pole s).comp measurable_snd).mul (orbit_meas hm))).aestronglyMeasurable
      (ae_of_all _ fun p => ?_)
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (bump_mem _).1,
      Real.norm_of_nonneg (ribbon_nn _ _ _ _),Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (orbit_abs hh p.1 p.2) (ribbon_nn _ _ _ _)) (bump_mem _).1).trans_eq (by ring)
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with σ
  simp_rw [mul_left_comm (bump _) (ribbon _ _ _ _),integral_const_mul]
  exact congrArg (ribbon b pole s σ * ·) (scalar_frame hm hh (arm σ))

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
