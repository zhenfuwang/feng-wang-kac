import FengWangKac.BoltzmannSpatialCoefficients

/-! # A common translation cost for the incoming and outgoing velocity balls -/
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

def fee (γ R r s : ℝ) (f : Velocity → ℝ) (x v : Velocity) (J : Spin) :=
  R^γ * (2*s/r * |f (partner v J)-f (partner x J)| + 4*Raw.turn f v s J)

theorem fee_nn (hr : 0 < r) (hR : 0 < R) (hs : FoldAngle s) :
    0 ≤ fee γ R r s f x v J := by
  have h := hs.1
  have ht := Raw.turn_nonneg f v s J
  unfold fee
  positivity

theorem fees (hf : Profile f M δ) (hr : 0 < r) (hR : 0 < R) (hs : FoldAngle s)
    (hv : ‖v-x‖ ≤ 2*r) (γ : ℝ) :
    Expected (spinLaw 0) (fee γ R r s f x v) (36*M*R^γ*s) := by
  have hh := hs.1
  have hm := hf.pos
  refine ((((hf.shift x v).scale (show 0 ≤ 2*s/r by positivity)).add
    ((hf.angular v s hs).scale (show (0:ℝ) ≤ 4 by norm_num))).scale
    (Real.rpow_nonneg hR.le γ)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hv hm.le) (by positivity : 0 ≤ 2*s/r)) le_rfl)
    (Real.rpow_nonneg hR.le γ)) (le_of_eq ?_)
  field_simp
  ring

theorem radial (hγ : VerySoft γ) (hR : R ∈ Ioc (0:ℝ) 1) (hd : R ≤ d) :
    d^γ*d ≤ R^γ ∧ d^γ*(1+d) ≤ 2*R^γ := by
  have hd' := hR.1.trans_le hd
  have h : d^γ*d ≤ R^γ := by
    rw [← Real.rpow_add_one hd'.ne']
    refine (Real.rpow_le_rpow_of_nonpos hR.1 hd (by linarith [hγ.2] : γ+1 ≤ 0)).trans ?_
    rw [Real.rpow_add_one hR.1.ne']
    exact mul_le_of_le_one_right (Real.rpow_nonneg hR.1.le _) hR.2
  exact ⟨h,by linarith only [h,Real.rpow_le_rpow_of_nonpos hR.1 hd hγ.nonpos]⟩

theorem coefficient (hγ : VerySoft γ) (hR : R ∈ Ioc (0:ℝ) 1) (hs : FoldAngle s)
    (hp : Probe r ψ) (hd : R ≤ |J.1|) (x v : Velocity) :
    |J.1|^γ * |LocalMass.kick ψ x v (Boltzmann.kick s J)| ≤ R^γ * (2*s/r) := by
  have hr := hp.radius
  have ht := hs.1
  refine (mul_le_mul_of_nonneg_left (change_abs hp hs x v J) (by positivity : 0 ≤ |J.1|^γ)).trans ?_
  exact le_trans (by ring_nf; exact le_rfl : _ ≤ (|J.1|^γ * |J.1|) * (2*s/r))
    (mul_le_mul_of_nonneg_right (radial hγ hR hd).1 (by positivity))

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
