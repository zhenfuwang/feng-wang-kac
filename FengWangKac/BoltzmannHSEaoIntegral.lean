import FengWangKac.BoltzmannHSEaoOrbit

/-! # The isotropic reserve formula and integrability of its angular representation -/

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

theorem reserve_scalar (hb : Charges b ν₀ G) (hp : Probe r ψ) (hf : Density f)
    (hs : 0 < s) (X : ℝ) (x : Velocity) :
    (∫ w, reserve b s X ψ f x w) =
      ∫ σ, ribbon b pole s σ * ringValue (response X ψ f x) ‖arm σ‖ ∂surface := by
  let Q := fun z => reserve b s X ψ f x (x-z)
  have hQ : Measurable Q := by
    have hm : Measurable (reserve b s X ψ f x) := by
      have he : reserve b s X ψ f x = fun w => ∫ σ, reserveField b s X ψ f x (w,σ) ∂surface :=
        funext (reserve_eq _ _ _ _ _ _)
      rw [he]
      exact (reserve_meas hp hf b s X x).stronglyMeasurable.integral_prod_right'.measurable
    exact hm.comp (measurable_const.sub measurable_id)
  have hI : Integrable Q := (integrable_comp_sub_left _ x).mpr (reserve_int hb hp hf hs X x)
  have hm := (response_cont hf hp X x).measurable
  have hh := response_abs hf hp X x
  refine (integral_sub_left_eq_self (reserve b s X ψ f x) volume x).symm.trans
    ((radial_frame hQ hI).symm.trans (Eq.trans ?_ (orbit_average hb hs hm hh)))
  apply integral_congr_ae
  have h₀ : ∀ᵐ z : Velocity ∂volume, z ≠ 0 := by simp [ae_iff]
  filter_upwards [h₀] with z hz
  have hu : ‖z‖ = ‖‖z‖ • (pole:Velocity)‖ := by simp [norm_smul]
  rw [frame_fst hu Q,← orbit_radial hb hs hm hh z,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun U => reserve_rotated b s X ψ f x U (norm_pos_iff.mpr hz))

def ringMass := ∫ z : Velocity, bump ‖z‖

theorem ring_int : Integrable (fun z : Velocity => bump ‖z‖) := by simpa using bump_int 0

theorem ring_pos : 0 < ringMass := by
  let z := (3/2:ℝ) • (pole:Velocity)
  have hz : bump ‖z‖ ≠ 0 := by norm_num [z,bump,norm_smul]
  exact integral_pos_of_integrable_nonneg_nonzero (bump_cont.comp continuous_norm) ring_int
    (fun _ => (bump_mem _).1) hz

theorem ringValue_meas (hm : Measurable F₀) : Measurable (ringValue F₀) := by
  have hh : Measurable (fun p : ℝ × Velocity => bump ‖p.2‖ * F₀ (p.1 • p.2)) :=
    (bump_cont.measurable.comp measurable_snd.norm).mul
      (hm.comp (measurable_fst.smul measurable_snd))
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem ringValue_abs (hh : ∀ z, |F₀ z| ≤ B) (t : ℝ) :
    |ringValue F₀ t| ≤ ringMass*B := by
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _) (ring_int.mul_const B)
    (ae_of_all _ fun z => ?_)).trans_eq ?_)
  · dsimp only
    rw [abs_mul,abs_of_nonneg (bump_mem _).1]
    exact mul_le_mul_of_nonneg_left (hh _) (bump_mem _).1
  rw [integral_mul_const,ringMass]

theorem angular_int (hb : Charges b ν₀ G) (hp : Probe r ψ) (hf : Density f)
    (hs : 0 < s) (X : ℝ) (x : Velocity) :
    Integrable (fun σ => ribbon b pole s σ * ringValue (response X ψ f x) ‖arm σ‖) surface := by
  have hm := (ringValue_meas (response_cont hf hp X x).measurable).comp arm_cont.norm.measurable
  have hi := (ribbon_bound hb pole hs).integrable.mul_const (ringMass*2)
  refine hi.mono' ((ribbon_meas _ _ _).mul hm).aestronglyMeasurable (ae_of_all _ fun σ => ?_)
  rw [norm_mul,Real.norm_of_nonneg (ribbon_nn _ _ _ _),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (ringValue_abs (response_abs hf hp X x) _) (ribbon_nn _ _ _ _)

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
