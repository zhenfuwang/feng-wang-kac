import FengWangKac.BoltzmannSpatialSigned
import FengWangKac.BoltzmannSpatialCommutator

/-! # Combining the signed translation gain with the linear angular rate -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Comparison

theorem two_rates (hs : 0 < s) (hr : 0 < r) (hq : q ∈ Icc (0:ℝ) 1)
    (hn : 0 ≤ N) (hp : 0 ≤ P) (hu : Z ≤ N + P*s) (hv : Z ≤ P*r^δ) :
    Z ≤ N + P*r^(δ*(1-q))*s^q := by
  rw [Real.rpow_mul hr.le, mul_assoc P]
  have he {y : ℝ} (hy : 0 < y) : y^(1-q)*y^q = y := by
    rw [← Real.rpow_add hy,sub_add_cancel,Real.rpow_one]
  rcases le_total s (r^δ) with h|h
  · refine hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hp))
    exact (he hs).symm.trans_le (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hs.le h (sub_nonneg.mpr hq.2)) (by positivity))
  exact le_add_of_nonneg_of_le hn (hv.trans (mul_le_mul_of_nonneg_left
    ((he (by positivity : 0 < r^δ)).symm.trans_le (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) h hq.1) (by positivity))) hp))

def discounted (γ M δ q R r : ℝ) :=
  2*M*size r * (6*M*Morrey.price γ*r^(δ-q)*R^(3+γ+q)) +
    2*M*size r * (36*M*factor γ*R^γ)*r^(δ*(1-q))

theorem discounted_nn (hr : 0 < r) (hR : 0 < R) (hm : 0 < M) (γ δ q : ℝ) :
    0 ≤ discounted γ M δ q R r := by
  have hn := Morrey.price_nonneg γ
  unfold discounted size factor
  positivity

theorem discounted_bound (hf : Profile f M δ) (hr : r ∈ Ioc (0:ℝ) 1) (hh : ‖h‖ ≤ r)
    (hγ : VerySoft γ) (hs : FoldAngle s) (hR : R ∈ Ioc (0:ℝ) 1)
    (hq : q ∈ Icc δ 1) (x : Velocity) :
    |∫ z, correction γ (LocalMass.gap r h) f x s z ∂drive| ≤
      discounted γ M δ q R r * s^q := by
  have hp := hr.1
  have ha := hR.1
  have ht := hs.1
  have hm := hf.pos
  have he := Morrey.price_nonneg γ
  have hk : 1 ≤ factor γ := by unfold factor; linarith
  have hk' : 0 < factor γ := zero_lt_one.trans_le hk
  have hd : 0 ≤ size r := by unfold size; positivity
  have h₁ := abs_integral_le_integral_abs.trans
    (correction_cost hf (probe_gap hp hh) hs hγ hR hq x).le
  have h₂ := signed_bound hf hr hh hγ hs x
  unfold discounted
  rw [add_mul]
  refine two_rates ht hp ⟨hf.exponent.1.trans hq.1,hq.2⟩ (by positivity) (by positivity) ?_ ?_
  · refine h₁.trans ?_
    rw [rate,Real.mul_rpow ht.le ha.le,Real.rpow_add ha,Real.rpow_add ha,Real.rpow_ofNat]
    have h₃ : 0 ≤ 2*M*size r*(36*M*R^γ)*s := by positivity
    linarith only [le_mul_of_one_le_right h₃ hk]
  have h₃ : 1 ≤ R^γ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha hR.2
    (by linarith [hγ.2])
  have h₄ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ 2*allowance γ M δ r*size r from mul_nonneg
      (mul_nonneg zero_le_two (allowance_nn hp _ _ _)) hd)
  refine h₂.trans ?_
  have h₅ := mul_nonneg (mul_nonneg zero_le_two (allowance_nn hp γ M δ)) hd
  unfold allowance at *
  linarith only [h₄,h₅]

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
