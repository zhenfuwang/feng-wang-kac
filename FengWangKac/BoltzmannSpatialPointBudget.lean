import FengWangKac.BoltzmannSpatialPointPrice

/-! # Integrating one translated product over the spin variable -/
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

open Decay
variable {v₂ w₂ : Velocity} {P₁ P₂ P₃ P₄ : Spin → Velocity}

def amount (γ M : ℝ) := 4*M^2*Morrey.price γ + 16*M + 32*M^2

theorem amount_nn (hM : 0 < M) (γ : ℝ) : 0 ≤ amount γ M := by
  have he := Morrey.price_nonneg γ
  unfold amount
  positivity

theorem toll_cost (hf : Profile f M δ) (hr : r ∈ Ioc (0:ℝ) 2) (hγ : VerySoft γ)
    (hp : Marginal P₁)
    (ht : Expected (spinLaw 0) (fun J => |f (P₂ J)-f (P₁ J)|/(1+|J.1|)) (8*M*r)) :
    Expected (spinLaw 0) (fun J => toll γ M δ r f (P₁ J) (P₂ J) J) (amount γ M*r^δ) := by
  have hm := hf.pos
  have hh := hr.1
  have hi := (Raw.inner_estimate hγ).scale (show 0 ≤ 4*M^2*r^δ by positivity)
  have hv : Expected volume f 1 := ⟨hf.integrable,hf.mass.le⟩
  have hj := (hp hv hf.measurable zero_le_one).scale (show 0 ≤ 2*M*r^δ by positivity)
  have he : r ≤ 2*r^δ := by
    rcases le_total r 1 with h|h
    · linarith only [hh,Real.self_le_rpow_of_le_one hh.le h hf.exponent.2.le]
    linarith only [hr.2,Real.one_le_rpow h hf.exponent.1]
  refine (hi.add (hj.add (ht.scale (by positivity : 0 ≤ 2*M)))).trans ?_
  unfold amount Morrey.price
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg M)]

theorem translation_toll (hf : Profile f M δ) (hr : r ∈ Ioc (0:ℝ) 2) (hh : ‖h‖ ≤ r)
    (hγ : VerySoft γ) (hp : Marginal P₁) (hm : Measurable P₁) :
    Expected (spinLaw 0) (fun J => toll γ M δ r f (P₁ J) (P₁ J+h) J)
      (amount γ M*r^δ) := by
  apply toll_cost hf hr hγ hp (P₂ := fun J => P₁ J+h)
  have hn := hf.pos
  have hv : Expected volume (fun v => |f (v+h)-f v|) (‖h‖*M) := by
    refine ⟨((hf.integrable.comp_add_right h).sub hf.integrable).abs,?_⟩
    simpa only [sub_neg_eq_add,norm_neg] using hf.translate (-h)
  have hj := ((hf.measurable.comp (measurable_id.add (measurable_const (a := h)))).sub
    hf.measurable).abs
  refine ((hp hv hj (by positivity)).mono ((hj.comp hm).div
    ((measurable_const (a := (1:ℝ))).add measurable_fst.abs))
    (fun _ => div_nonneg (abs_nonneg _) (add_nonneg zero_le_one (abs_nonneg _)))
    (fun _ => div_le_self (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hh hn.le]

theorem angular_toll (hf : Profile f M δ) (hs : FoldAngle s) (hγ : VerySoft γ)
    (v : Velocity) :
    Expected (spinLaw 0) (fun J => toll γ M δ s f (partner v J) (Raw.mate v s J) J)
      (amount γ M*s^δ) :=
  toll_cost hf ⟨hs.1,by linarith [hs.2,Real.pi_le_four]⟩ hγ
    (incoming_marginal v) (P₂ := Raw.mate v s) (hf.angular v s hs)

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
