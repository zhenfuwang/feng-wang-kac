import FengWangKac.BoltzmannScorePowerMask

/-! # An exact majorant for each moving quadratic functional -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow

variable {V₀ : Velocity → Velocity} {W₀ : Velocity → ℝ}

theorem scale_sq (hn : 0 ≤ W₀ v) (V₀ : Velocity → Velocity) :
    ‖((fun x => √(W₀ x)) • V₀) v‖^2 = W₀ v * ‖V₀ v‖^2 := by
  change ‖√(W₀ v) • V₀ v‖^2 = _
  rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hn]

theorem moving_sq (hn : 0 ≤ W₀ v) (hf : PositiveDensity f) (hg : 0 < g v) :
    ‖(moving W₀ g f • halfGradient f) v‖^2 =
      W₀ v * min (g v) (f v) * magnitude f v ^ 2 := by
  have hp := hf.pos v
  have hh := mul_nonneg hn (div_nonneg (le_min hg.le hp.le) hp.le)
  change ‖moving W₀ g f v • halfGradient f v‖^2 = _
  rw [moving,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt hh,
    half_eq hf,FisherAt,magnitude]
  field_simp

theorem support (hf : PositiveDensity f) (hg : 0 < g v) (hn : 0 < ν₀)
    (k n : ℕ) (V₀ : Velocity → Velocity) :
    let W₀ := mask n (multiplier k ν₀ g V₀)
    ‖(moving W₀ g f • halfGradient f) v‖^2 ≤
      2/(2+ν₀) * target k ν₀ f v +
      ν₀/(2+ν₀) * ‖((fun x => √(W₀ x)) • V₀) v‖^2 := by
  dsimp only
  have hw := mask_nn (multiplier_nn k ν₀ g V₀) n v
  rw [moving_sq hw hf hg,scale_sq hw,mask]
  split
  · rw [multiplier,← score_square hg]
    exact quadratic hn (show 0 ≤ magnitude f v from norm_nonneg _)
      (norm_nonneg (weakScore g V₀ v)) hg.le (hf.pos _).le (pow_nonneg (bracket_pos v).le _)
  simp only [zero_mul,mul_zero,add_zero]
  exact mul_nonneg (by positivity) (target_nn hf _ _ _)

theorem weighted_bound (hs : S.Limit φ u) (ht : 0 ≤ t) (hn : 0 < ν₀)
    (hg : SobolevSlice (u t) V₀) (i : ℕ) (n : ℕ)
    (h : Expected volume (target k ν₀ (S.path (φ i) t)) K) :
    let W₀ := mask n (multiplier k ν₀ (u t) V₀)
    (∫ v, ‖(moving W₀ (u t) (S.path (φ i) t) • S.gradients φ t i) v‖^2) ≤
      2/(2+ν₀) * K + ν₀/(2+ν₀) * ∫ v, ‖((fun x => √(W₀ x)) • V₀) v‖^2 := by
  intro W
  have hw := mask_meas (multiplier_meas (hs.density t ht).measurable hg.measurable k ν₀) n
  have ha := moving_scalar hs ht hw (mask_nn (multiplier_nn _ _ _ _) n) (mask_le n _)
  have hv := smul_l2 ha.limit ha.upper hg.mem
  have hu := smul_l2 (ha.measurable i) (ha.bound i) (S.gradients_mem (φ := φ) ht i)
  have hi := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hj := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  have hp : Expected volume (fun v => ‖((fun x => √(W x)) • V₀) v‖^2)
      (∫ v, ‖((fun x => √(W x)) • V₀) v‖^2) := ⟨hi,le_rfl⟩
  have hh := (h.scale (by positivity : (0:ℝ) ≤ 2/(2+ν₀))).add
    (hp.scale (by positivity : 0 ≤ ν₀/(2+ν₀)))
  exact le_trans (integral_mono_ae hj hh.integrable ((hs.positive_ae ht).mono fun v hv' =>
    support (S.positive _ ht) hv' hn k n V₀)) hh.le

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
