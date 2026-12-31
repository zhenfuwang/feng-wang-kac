import FengWangKac.BoltzmannHSEaoFrame

/-! # Factoring the angular reserve through a fixed incoming axis -/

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

def response (X : ℝ) (ψ f : Velocity → ℝ) (x z : Velocity) :=
  gate X x * (sample ψ f (x-z) - sample ψ f x)

theorem response_cont (hf : Density f) (hp : Probe r ψ) (X : ℝ) (x : Velocity) :
    Continuous (response X ψ f x) :=
  continuous_const.mul (((hp.sample_cont hf).comp
    (continuous_const.sub continuous_id)).sub continuous_const)

theorem response_abs (hf : Density f) (hp : Probe r ψ) (X : ℝ) (x z : Velocity) :
    |response X ψ f x z| ≤ 2 := by
  have hy (y : Velocity) : |sample ψ f y| ≤ 1 :=
    (hp.le hf y).trans ((setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans_eq
      hf.mass)
  rw [response,abs_mul,abs_of_nonneg (gate_nn _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (gate_le _ _)).trans
    ((abs_sub _ _).trans ((add_le_add (hy _) (hy _)).trans_eq (by norm_num)))

def arm (σ : Direction) := (2:ℝ)⁻¹ • ((σ:Velocity)-pole)

theorem arm_cont : Continuous arm := by unfold arm; fun_prop

theorem arm_window (hs : bend pole σ ∈ Ioc s (2*s)) :
    ‖arm σ‖ ∈ Icc (s/4) s := by
  rw [arm,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹),norm_sub_rev]
  unfold bend at hs
  constructor
  · linarith [hs.1,angle_chord pole σ]
  linarith [hs.2,Fisher.Weighted.chord_le_angle pole σ]

theorem rotated_axis (x : Velocity) (U : Frame) (hd : 0 < d) :
    incoming (x,x-frameMap U (d • (pole:Velocity))) = rotate U pole := by
  have hh : speed (x,x-frameMap U (d • (pole:Velocity))) = d := by
    simp [speed,relative,norm_smul,abs_of_pos hd]
  apply Subtype.ext
  rw [incoming_eq (by rw [hh]; exact hd.ne'),hh,relative]
  dsimp only
  rw [sub_sub_cancel,map_smul,inv_smul_smul₀ hd.ne']
  rfl

theorem rotated_jump (x : Velocity) (U : Frame) (σ : Direction) (hd : 0 < d) :
    shift (x,x-frameMap U (d • (pole:Velocity))) (rotate U σ) =
      frameMap U (d • arm σ) := by
  have hh : speed (x,x-frameMap U (d • (pole:Velocity))) = d := by
    simp [speed,relative,norm_smul,abs_of_pos hd]
  rw [shift,hh,rotated_axis x U hd,arm,map_smul,map_smul,map_sub]
  change _ • (frameMap U σ - frameMap U pole) = _
  module

theorem reserve_rotated (b : Angular) (s X : ℝ) (ψ f : Velocity → ℝ)
    (x : Velocity) (U : Frame) (hd : 0 < d) :
    reserve b s X ψ f x (x-frameMap U (d • (pole:Velocity))) =
      bump d * ∫ σ, ribbon b pole s σ *
        response X ψ f x (frameMap U (d • arm σ)) ∂surface := by
  rw [reserve,sub_sub_cancel,LinearIsometryEquiv.norm_map,norm_smul,unit_norm,mul_one,
    Real.norm_of_nonneg hd.le,rotated_axis x U hd]
  apply congrArg (bump d * ·)
  rw [← (turn_preserving (frameMap U)).integral_comp' (fun σ =>
    ribbon b (rotate U pole) s σ * step X ψ f x (x-frameMap U (d • (pole:Velocity))) σ)]
  apply integral_congr_ae
  filter_upwards with σ
  have he : ribbon b (rotate U pole) s (rotate U σ) = ribbon b pole s σ := by
    have hh : dot (rotate U pole) (rotate U σ) = dot pole σ := dot_turn (frameMap U) rfl σ
    simp only [ribbon,bend,hh]
  change ribbon b (rotate U pole) s (rotate U σ) * step X ψ f x _ (rotate U σ) = _
  rw [he,step,rotated_jump x U σ hd]
  rfl

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
