import FengWangKac.BoltzmannGradientSumLimit

/-! # A pointwise estimate for the weak gradient truncated at the score scale -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace GradientSum
open Appendix.Regularized Fisher Fisher.LocalCap Fisher.Clipped
open Higher (basis norm_basis)
open Comparison Comparison.GradientChaos
open Sharp.Sobolev hiding radius_pos
open LocalMass LocalMass.Interior
open LogPeak
open MassTime (radius_pos radius_one)
local notation "dy" => MassTime.radius

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i k j₀ : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ j σ : ℝ}
variable {W : ℕ → ℝ} {X₀ : ℕ → Velocity} {Z₀ : ℝ → ℝ}
variable {μ : Measure ℝ} {a₀ a₁ a₂ a₃ a₄ : ℝ}
variable {G : Velocity → Velocity} {z : ℝ}

theorem cut_scale (hp : 1 < p) (hu : 2*p < 3) (hz : 0 ≤ z)
    (hr : dy i ≤ r) (ν₀ : ℝ) :
    dy i^(2*p-2-ν₀) * (r^(1-2*p)*z) ≤
      dy i^(2*p-2-ν₀) * r^(-(2*p)) + z*ScaleSum.factorAt p ν₀ z i := by
  have hi := radius_pos i
  have ha := hi.trans_le hr
  have hs := slack_pos hu
  rcases le_total (z*r) 1 with h|h
  · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_nonneg hz (ScaleSum.band_nn hu hz ν₀ i))
    rw [sub_eq_add_neg,Real.rpow_add ha,Real.rpow_one]
    exact (show r*r^(-(2*p))*z = z*r*r^(-(2*p)) by ring).trans_le
      (mul_le_of_le_one_left (by positivity) h)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [mul_comm _ z,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hz
  rw [ScaleSum.factorAt,LogPeak.profile,← radius_inc,← radius_dec,
    show 2*p-1-(1+ν₀) = 2*p-2-ν₀ by ring]
  refine le_min ?_ ?_
  · refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hi hr
      (by linarith : 1-2*p ≤ 0)) (by positivity : 0 ≤ dy i^(2*p-2-ν₀))).trans_eq ?_
    rw [← Real.rpow_add hi,show 2*p-2-ν₀+(1-2*p) = -(1+ν₀) by ring,Real.rpow_neg hi.le]
  rw [mul_comm _ (r^_),show 1-2*p = -(2*p-1) by ring,
    Real.rpow_neg ha.le,← Real.inv_rpow ha.le]
  have hx : r⁻¹ ≤ z/slack p := by
    rw [← one_div,div_le_div_iff₀ ha hs]
    unfold slack
    linarith
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hx (by linarith))
    (by positivity)

theorem gradient_eq (hf : Density f) (G : Velocity → Velocity) (v : Velocity) :
    GradientChaos.modulus f G v = f v*‖weakScore f G v‖ := by
  rw [GradientChaos.modulus,weakScore,norm_smul,Real.norm_eq_abs,abs_of_nonneg
    (inv_nonneg.mpr (Real.sqrt_nonneg _)),← mul_assoc]
  rcases (hf.nonneg v).eq_or_lt with h|h
  · simp [← h]
  exact congrArg (· * ‖G v‖) ((eq_mul_inv_iff_mul_eq₀ (Real.sqrt_pos.mpr h).ne').mpr
    (Real.mul_self_sqrt h.le))

theorem kernel (hf : Density f) (hp : 1 < p) (hu : 2*p < 3) (he : γ = -(2*p))
    (ν₀ : ℝ) (x v : Velocity) (i : ℕ) :
    let z := ‖weakScore f (canonical f) v‖
    dy i^(2*p-2-ν₀) * GradientChaos.charge γ (dy i) f x v ≤
      dy i^(2*p-2-ν₀) * Interior.cut f x (2*p) (dy i) v +
      f v*z*ScaleSum.factorAt p ν₀ z i := by
  intro z
  have hi := cut_scale hp hu (show 0 ≤ z from norm_nonneg _)
    (le_max_left (dy i) ‖v-x‖) ν₀
  rw [GradientChaos.charge,gradient_eq hf,GradientChaos.regularWeight,norm_sub_rev,
    show γ+1 = 1-2*p by linarith,Interior.cut]
  unfold z at *
  linarith only [mul_le_mul_of_nonneg_left hi (hf.nonneg v)]

end GradientSum
end FengWangKac.Boltzmann.Continuation.Viscosity
