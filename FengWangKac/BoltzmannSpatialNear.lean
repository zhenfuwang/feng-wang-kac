import FengWangKac.BoltzmannSpatialCoefficients

/-! # Joint small-angle and short-range cancellation for a frozen partner -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}

theorem weighted_product (hr : 0 < r) (hd : 0 < d)
    (hδ : δ ∈ Ico (0:ℝ) 1) (hq : q ∈ Icc δ 1) (hM : 0 ≤ M)
    (hg : 0 ≤ G) (h₁ : G ≤ 2) (h₂ : G ≤ 2*d/r) :
    M * (2*r+d)^δ * G ≤ 6*M * r^(δ-q) * d^q := by
  have bound {a b : ℝ} (ha : a ≤ 3*b) (hb : 0 < b) (hp : 0 ≤ a) : a^δ ≤ 3*b^δ :=
    (Real.rpow_le_rpow hp ha hδ.1).trans (by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hb.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le
        (by norm_num) hδ.2.le) (by positivity))
  rcases le_total d r with h|h
  · have he : d/r ≤ (d/r)^q :=
      Real.self_le_rpow_of_le_one (by positivity) ((div_le_one hr).mpr h) hq.2
    have hx : G ≤ 2*(d/r)^q := h₂.trans (by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left he zero_le_two)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (bound (show 2*r+d ≤ 3*r by linarith) hr (by positivity)) hM) hx hg (by positivity)).trans_eq ?_
    rw [Real.div_rpow hd.le hr.le,Real.rpow_sub hr]
    ring
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (bound
    (show 2*r+d ≤ 3*d by linarith) hd (by positivity)) hM) h₁ hg (by positivity)).trans ?_
  have hh : d^δ ≤ r^(δ-q)*d^q := by
    calc
      _ = d^(δ-q)*d^q := by rw [← Real.rpow_add hd,sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hr h (sub_nonpos.mpr hq.1)) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hh hM]

theorem near (hf : Profile f M δ) (hp : Probe r ψ) (hs : FoldAngle s)
    (hq : q ∈ Icc δ 1) (hJ : 0 < |J.1|) (x v : Velocity) :
    |f (partner v J)-f (partner x J)| * |LocalMass.kick ψ x v (Boltzmann.kick s J)| ≤
      6*M * r^(δ-q) * (s*|J.1|)^q := by
  have hr := hp.radius
  have hM := hf.pos
  have h := mul_pos hs.1 hJ
  by_cases hv : 2*r+‖Boltzmann.kick s J‖ ≤ ‖v-x‖
  · rw [LocalMass.kick_zero hp hv,abs_zero,mul_zero]
    positivity
  have hg : ‖partner v J - partner x J‖ ≤ 2*r+s*|J.1| := by
    rw [partner,partner,sub_sub_sub_cancel_right]
    exact (le_of_not_ge hv).trans (add_le_add le_rfl (angle_kick hs _))
  exact (mul_le_mul_of_nonneg_right ((hf.change _ _).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hg hf.exponent.1) hM.le))
      (abs_nonneg _)).trans
    (weighted_product hr h hf.exponent hq hM.le (abs_nonneg _)
      (change_cap hp _ _ _) (change_abs hp hs _ _ _))

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
