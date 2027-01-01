import FengWangKac.BoltzmannSpatialShift

/-! # Hölder gain for the translated product in both velocity coordinates -/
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

def factor (γ : ℝ) := 3*Morrey.price γ+17

def allowance (γ M δ r : ℝ) := M^2*r^δ*factor γ

theorem allowance_nn (hr : 0 < r) (γ M δ : ℝ) : 0 ≤ allowance γ M δ r := by
  have hn := Morrey.price_nonneg γ
  unfold allowance factor
  positivity

def Marginal (p : Spin → Velocity) : Prop :=
  ∀ {g : Velocity → ℝ} {B : ℝ}, Expected volume g B → Measurable g → 0 ≤ B →
    Expected (spinLaw 0) (fun J => g (p J)) (8*B)

theorem incoming_marginal (v : Velocity) : Marginal (partner v) :=
  fun he hm hp => (Raw.partner_value he hm v).trans (by linarith)

theorem outgoing_marginal (v : Velocity) (hs : FoldAngle s) :
    Marginal (Raw.mate v s) :=
  fun he hm hp => Raw.mate_value hs he hm hp v

theorem charge_budget (hf : Profile f M δ) (hr : r ∈ Ioc (0:ℝ) 1) (hh : ‖h‖ ≤ r)
    (hγ : VerySoft γ) {p : Spin → Velocity} (hp : Marginal p) (x : Velocity) :
    Expected (spinLaw 0) (fun J => charge γ M δ r f x h (p J) J)
      (allowance γ M δ r) := by
  have hm := hf.pos
  have hu : Expected volume f 1 := ⟨hf.integrable,hf.mass.le⟩
  have hv : Expected volume (fun v => |f (v+h)-f v|) (r^δ*M) := by
    refine ⟨((hf.integrable.comp_add_right h).sub hf.integrable).abs,?_⟩
    have he := hf.translate (-h)
    simp only [sub_neg_eq_add,norm_neg] at he
    exact he.trans (mul_le_mul_of_nonneg_right (hh.trans
      (Real.self_le_rpow_of_le_one hr.1.le hr.2 hf.exponent.2.le)) hm.le)
  have hs : Expected (spinLaw 0) (fun J => localPower γ (spoke J 0)) (Morrey.price γ) := by
    have ha := Morrey.scaled_price hγ zero_lt_one
    simp only [inv_one,one_smul,one_pow,one_mul] at ha
    exact ⟨(Raw.volume_spoke 0).integrable_comp_of_integrable ha.integrable,
      (integral_preserving (Raw.volume_spoke 0) ha.integrable.aestronglyMeasurable).trans_le ha.le⟩
  have hr' := hr.1
  have hi := (hp hu hf.measurable zero_le_one).add (Raw.partner_value hu hf.measurable x)
  have hj := hp hv ((hf.measurable.comp (measurable_id.add measurable_const)).sub
    hf.measurable).abs (by positivity)
  refine ((hs.scale (by positivity : 0 ≤ 3*M^2*r^δ)).add
    (((hi.scale (by positivity : 0 ≤ M*r^δ))).add (hj.scale hm.le))).trans ?_
  have hx := mul_le_mul_of_nonneg_right (show M ≤ M^2 from by nlinarith [hf.one])
    (show 0 ≤ r^δ by positivity)
  unfold allowance factor
  linarith only [hx]

def boundPair (γ M δ r : ℝ) (f : Velocity → ℝ) (x h : Velocity)
    (p : Velocity → Spin → Velocity) (z : Spin × Velocity) :=
  block r x z.2 * charge γ M δ r f x h (p z.2 z.1) z.1

theorem boundPair_budget (hf : Profile f M δ) (hr : r ∈ Ioc (0:ℝ) 1) (hh : ‖h‖ ≤ r)
    (hγ : VerySoft γ) {p : Velocity → Spin → Velocity}
    (hm : Measurable (Function.uncurry p)) (hp : ∀ v, Marginal (p v)) (x : Velocity) :
    Expected drive (boundPair γ M δ r f x h p) (allowance γ M δ r * size r) := by
  have ht : Measurable ((boundPair γ M δ r f x h p) ∘ Prod.swap) := by
    have h₁ := (radial_meas γ).comp ((Raw.volume_spoke 0).measurable.comp
      (measurable_snd : Measurable (Prod.snd : Velocity × Spin → Spin)))
    have h₂ := hf.measurable.comp (continuous_partner (continuous_const (y := x))
      (continuous_snd : Continuous (Prod.snd : Velocity × Spin → Spin))).measurable
    exact ((block_meas x r).comp measurable_fst).mul ((measurable_const.mul h₁).add
      ((measurable_const.mul ((hf.measurable.comp hm).add h₂)).add
        (measurable_const.mul (((hf.measurable.comp (hm.add measurable_const)).sub
          (hf.measurable.comp hm)).abs))))
  refine Fisher.Temporal.reverse (Fisher.Temporal.joint ht
    (fun _ => mul_nonneg (block_nn _ _ _) (charge_nn hf hr.1 _ _ _ _ _))
      ((block_cost hr.1 x).scale (allowance_nn hr.1 γ M δ)) ?_)
  refine ae_of_all _ fun v => ?_
  exact ((charge_budget hf hr hh hγ (hp v) x).scale (block_nn r x v)).trans
    (le_of_eq (mul_comm _ _))

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
