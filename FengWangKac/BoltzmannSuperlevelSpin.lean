import FengWangKac.BoltzmannSuperlevelPair

/-! # Transformation of the incoming and scattered partner integrals -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {Z H : ℝ → ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}

def load (M : ℝ) (f : Velocity → ℝ) (z : Spin × Velocity) :=
  gate M f z.2 * f (partner z.2 z.1)

theorem load_meas (hf : Density f) (M : ℝ) : Measurable (load M f) :=
  ((gate_meas hf.measurable M).comp measurable_snd).mul
    (hf.measurable.comp (continuous_partner continuous_snd continuous_fst).measurable)

theorem load_nn (hf : Density f) (M : ℝ) (z : Spin × Velocity) : 0 ≤ load M f z :=
  mul_nonneg (gate_mem _ _ _).1 (hf.nonneg _)

theorem load_bound (hf : Density f) (γ : ℝ)
    (hh : Expected volume (weightedPair γ (gate M f) f) K) :
    Expected ((spinLaw γ).prod volume) (load M f) K := by
  let F := weightedPair γ (gate M f) f
  let H := fun v => ∫ w, F (v,w)
  have he : Expected volume H K :=
    ⟨hh.integrable.integral_prod_left,(integral_prod F hh.integrable).symm.trans_le hh.le⟩
  have hi : Expected (volume.prod (spinLaw γ)) (fun z => load M f z.swap) K := by
    refine Fisher.Temporal.joint ((load_meas hf M).comp measurable_swap)
      (fun _ => load_nn hf M _) he ?_
    filter_upwards [hh.integrable.prod_right_ae] with v hv
    have hj : Expected volume (fun w => F (v,w)) (H v) := ⟨hv,le_rfl⟩
    have hf' := hf.measurable
    suffices hk : Expected (powerLaw γ) (fun z => gate M f v * f (v-z)) (H v) from
      spinLaw_expected γ 0 (by fun_prop) hk
    rw [powerLaw_expected]
    have hx := expectedReflection hj v
    simpa only [F,weightedPair,sub_right_comm v _ v,sub_self,zero_sub,norm_neg,
      mul_left_comm] using hx
  exact Fisher.Temporal.reverse hi

theorem incoming_spin (M : ℝ) (f : Velocity → ℝ) (s : ℝ) (z : Spin × Velocity) :
    incoming M f (eventAt z.2 s z.1) = load M f z := by
  change gate M f z.2 * f (draw z.2 s z.1).1 = _
  rw [draw_partner]
  rfl

theorem outgoing_spin (hf : Density f) (hγ : VerySoft γ)
    (hi : Integrable (load M f) ((spinLaw γ).prod volume)) (hs : FoldAngle s) :
    Integrable (fun z : Spin × Velocity => outgoingMass M f (eventAt z.2 s z.1))
      ((spinLaw γ).prod volume) ∧
    (∫ z : Spin × Velocity, outgoingMass M f (eventAt z.2 s z.1)
      ∂(spinLaw γ).prod volume) =
      gainFactor γ s * ∫ z, load M f z ∂(spinLaw γ).prod volume := by
  obtain ⟨T,hT,_,_,hp⟩ := gain_transform hs.half_pos γ
  have hP := hT.prod (MeasurePreserving.id (volume : Measure Velocity))
  rw [Measure.prod_smul_left] at hP
  have hu : (fun z : Spin × Velocity => outgoingMass M f (eventAt z.2 s z.1))
      =ᵐ[(spinLaw γ).prod volume] (load M f ∘ Prod.map T id) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
    change gate M f z.2 * f (outgoing (z.2,(draw z.2 s z.1).1) (draw z.2 s z.1).2).2 =
      gate M f z.2 * f (partner z.2 (T z.1))
    rw [draw_outgoing _ _ hz,hp]
  have h₁ := hi.smul_measure (c := ENNReal.ofReal (gainFactor γ s)) ENNReal.ofReal_ne_top
  refine ⟨(hP.integrable_comp_of_integrable h₁).congr hu.symm,(integral_congr_ae hu).trans ?_⟩
  have h₂ := integral_preserving hP (load_meas hf M).aestronglyMeasurable
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (zero_le_one.trans
    (hs.gain_ge hγ))] at h₂
  exact h₂

end Superlevel
end FengWangKac.Boltzmann.Continuation.Viscosity
