import FengWangKac.BoltzmannEndpointStripGlobal
import FengWangKac.BoltzmannWeightedRowBounded

/-! # Translation and angular estimates for freezing the partner density -/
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

structure Profile (f : Velocity → ℝ) (M δ : ℝ) : Prop extends Density f where
  one : 1 ≤ M
  exponent : δ ∈ Ico (0:ℝ) 1
  upper : ∀ x, f x ≤ M
  change : ∀ x y, |f x - f y| ≤ M * ‖x-y‖^δ
  translate : Relaxation.TranslationBound f M
  angular : ∀ v s, FoldAngle s → Expected (spinLaw 0) (Raw.turn f v s) (8*M*s)

theorem Profile.pos (hf : Profile f M δ) : 0 < M := zero_lt_one.trans_le hf.one

theorem Profile.shift (hf : Profile f M δ) (x v : Velocity) :
    Expected (spinLaw 0) (fun J => |f (partner v J)-f (partner x J)|) (‖v-x‖*M) := by
  have he : Expected volume (fun w => |f (w-(x-v))-f w|) (‖v-x‖*M) := by
    refine ⟨((hf.integrable.comp_sub_right (x-v)).sub hf.integrable).abs,?_⟩
    rw [norm_sub_rev]
    exact hf.translate _
  have hm : Measurable (fun w => |f (w-(x-v))-f w|) :=
    ((hf.measurable.comp (measurable_id.sub measurable_const)).sub hf.measurable).abs
  have hh := Raw.partner_value he hm x
  simpa only [show ∀ J, partner x J - (x-v) = partner v J from
    fun _ => by unfold partner; abel] using hh

theorem angle_kick (hs : FoldAngle s) (J : Spin) :
    ‖Boltzmann.kick s J‖ ≤ s*|J.1| :=
  (hs.kick_le J).trans (mul_le_mul_of_nonneg_right (Real.sin_le hs.1.le) (abs_nonneg _))

theorem change_abs (hp : Probe r ψ) (hs : FoldAngle s) (x v : Velocity) (J : Spin) :
    |LocalMass.kick ψ x v (Boltzmann.kick s J)| ≤ 2*(s*|J.1|)/r :=
  (LocalMass.kick_le hp _ _ _).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (angle_kick hs _) zero_le_two) hp.radius.le)

theorem change_cap (hp : Probe r ψ) (x v z : Velocity) :
    |LocalMass.kick ψ x v z| ≤ 2 :=
  (abs_sub _ _).trans ((add_le_add (hp.bound _) (hp.bound _)).trans (by norm_num))

def block (r : ℝ) (x : Velocity) (v : Velocity) :=
  (closedBall x (2*r)).indicator (fun _ => (1:ℝ)) v

theorem block_meas (x : Velocity) (r : ℝ) : Measurable (block r x) :=
  measurable_const.indicator measurableSet_closedBall

theorem block_nn (r : ℝ) (x v : Velocity) : 0 ≤ block r x v :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) v

theorem block_one (h : ‖v-x‖ ≤ 2*r) : block r x v = 1 := by
  rw [block,indicator_of_mem (mem_closedBall.mpr (by rwa [dist_eq_norm]))]

def size (r : ℝ) := π*4/3 * (2*r)^3

theorem block_cost (hr : 0 < r) (x : Velocity) : Expected volume (block r x) (size r) := by
  have hi : IntegrableOn (fun _ : Velocity => (1:ℝ)) (closedBall x (2*r)) :=
    integrableOn_const measure_closedBall_lt_top.ne
  refine ⟨(integrable_indicator_iff measurableSet_closedBall).mpr hi,?_⟩
  rw [show block r x = (closedBall x (2*r)).indicator (fun _ => (1:ℝ)) by rfl,
    integral_indicator measurableSet_closedBall,setIntegral_const,smul_eq_mul,mul_one,
    volume_velocity_ball x (by positivity)]
  exact le_rfl

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
