import FengWangKac.BoltzmannHSEapBand

/-! # Damping at a spatial contact from the isotropic jump identity -/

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

theorem top_nn (hx : Top X ψ f x) : 0 ≤ tapered X ψ f x := by
  let y := X • (pole:Velocity)
  have hy : X ≤ ‖y‖ := by simpa [y,norm_smul] using le_abs_self X
  have hh := hx.maximal y
  have he : tapered X ψ f y = 0 := by simp [tapered,gate,loc_zero hy]
  exact he.ge.trans hh

def smoothed (ψ f : Velocity → ℝ) (x : Velocity) (t : ℝ) :=
  ∫ z : Velocity, bump ‖z‖ * sample ψ f (x-t • z)

theorem sample_unit (hf : Density f) (hp : Probe r ψ) (x : Velocity) :
    |sample ψ f x| ≤ 1 :=
  (hp.le hf x).trans ((setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans_eq
    hf.mass)

theorem smooth_int (hf : Density f) (hp : Probe r ψ) (x : Velocity) (t : ℝ) :
    Integrable (fun z : Velocity => bump ‖z‖ * sample ψ f (x-t • z)) := by
  have hm := (hp.sample_cont hf).comp
    (show Continuous (fun z : Velocity => x-t • z) by fun_prop)
  refine ring_int.mono' ((bump_cont.comp continuous_norm).mul hm).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [norm_mul,Real.norm_of_nonneg (bump_mem _).1,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (bump_mem _).1 (sample_unit hf hp _)

theorem ring_response (hf : Density f) (hp : Probe r ψ) (X : ℝ) (x : Velocity) (t : ℝ) :
    ringValue (response X ψ f x) t =
      gate X x * smoothed ψ f x t - ringMass * tapered X ψ f x := by
  rw [smoothed,ringMass,tapered,mul_left_comm (∫ z : Velocity, bump ‖z‖),
    ← mul_sub,← integral_mul_const,
    ← integral_sub (smooth_int hf hp x t) (ring_int.mul_const _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold response
  ring

def Offer (X K r W : ℝ) (ψ f : Velocity → ℝ) (x : Velocity) : Prop :=
  ∀ t ∈ Icc (K*r/4) (K*r), gate X x * smoothed ψ f x t ≤ W

def strength (l ν₀ : ℝ) := bandFloor l ν₀ * ringMass

theorem strength_pos (hl : 0 < l) (ν₀ : ℝ) : 0 < strength l ν₀ :=
  mul_pos (bandFloor_pos hl ν₀) ring_pos

theorem reserve_damping (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hf : Density f) (hp : Probe r ψ) (hx : Top X ψ f x)
    (hs : Separation K A L r) (hW : 0 ≤ W) (hw : Offer X K r W ψ f x) :
    r^ν₀ * (∫ w, reserve b (K*r) X ψ f x w) ≤
      K^(-ν₀)*(G*W-strength l ν₀*tapered X ψ f x) := by
  let Y := tapered X ψ f x
  have hY : 0 ≤ Y := top_nn hx
  have hr := hp.radius
  have hK := zero_lt_one.trans_le hs.band
  have hh := ribbon_bound hg pole hs.radius
  have hj := angular_int hg hp hf hs.radius X x
  have hu := hh.integrable.mul_const (W-ringMass*Y)
  rw [reserve_scalar hg hp hf hs.radius]
  refine (mul_le_mul_of_nonneg_left (integral_mono hj hu ?_)
    (show 0 ≤ r^ν₀ by positivity)).trans ?_
  · intro σ
    dsimp only
    by_cases ht : bend pole σ ∈ Ioc (K*r) (2*(K*r))
    · rw [ring_response hf hp]
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub (hw _ (arm_window ht)) le_rfl) (ribbon_nn _ _ _ _)
    simp [ribbon,ht]
  rw [integral_mul_const,mul_sub (∫ σ, _ ∂surface)]
  have hi := mul_le_mul_of_nonneg_right hh.le hW
  have hm := mul_le_mul_of_nonneg_right (band_lower hb hs.radius hs.band_small pole)
    (mul_nonneg ring_pos.le hY)
  refine (mul_le_mul_of_nonneg_left (sub_le_sub hi hm)
    (show 0 ≤ r^ν₀ by positivity)).trans_eq ?_
  rw [Real.mul_rpow hK.le hr.le,Real.rpow_neg hr.le]
  change _ = _*(G*W-strength l ν₀*Y)
  unfold strength
  field_simp

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
