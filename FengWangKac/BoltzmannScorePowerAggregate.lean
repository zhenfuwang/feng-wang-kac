import FengWangKac.BoltzmannScorePowerTranslate

/-! # Global bound after translation of the velocity variable -/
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

instance : SFinite region := by unfold region; infer_instance

theorem received_meas (hf : LogSlice f c C a A L) (k : ℕ) (ν₀ T : ℝ) :
    Measurable (fun p : Velocity × ℝ × Spin => received k ν₀ T f p.1 p.2.1 p.2.2) := by
  have hc : Continuous (fun p : Velocity × ℝ × Spin =>
      (p.1+kick p.2.1 p.2.2,p.2)) := by fun_prop
  have hm := (cost_meas hf k ν₀ T).comp hc.measurable
  simp only [Function.comp_def] at hm
  exact hm

theorem received_nn (hf : PositiveDensity f) (hT : 0 < T) (k : ℕ) (ν₀ : ℝ)
    (x : Velocity) (s : ℝ) (J : Spin) : 0 ≤ received k ν₀ T f x s J :=
  cost_nn hf hT k ν₀ _ _ _

theorem received_total (hf : LogSlice f c C a A L) (hT : 0 < T)
    (ht : Expected volume (target k ν₀ f) M) :
    Expected (volume.prod region) (fun p =>
      received k ν₀ T f p.1 p.2.1 p.2.2) (size * M) := by
  let F (p : Velocity × ℝ × Spin) := cost k ν₀ T f p.1 p.2.1 p.2.2
  have hi : Expected (volume.prod region) F (size*M) :=
    Temporal.joint (cost_meas hf k ν₀ T) (fun _ => cost_nn hf.density hT _ _ _ _ _)
      (ht.scale size_pos.le) (ae_of_all _ fun x => cost_total hf hT k ν₀ x)
  have he : Expected region (fun z => ∫ v, F (v,z)) (size*M) :=
    ⟨hi.integrable.integral_prod_right,(integral_prod_symm _ hi.integrable).symm.trans_le hi.le⟩
  have hh : Expected (region.prod volume) (fun p =>
      received k ν₀ T f p.2 p.1.1 p.1.2) (size*M) := by
    have hm := (received_meas hf k ν₀ T).comp measurable_swap
    simp only [Function.comp_def,Prod.fst_swap,Prod.snd_swap] at hm
    refine Temporal.joint hm
      (fun p => received_nn hf.density hT _ _ _ _ _) he ?_
    filter_upwards [hi.integrable.prod_left_ae] with z hz
    exact ⟨hz.comp_add_right _, (integral_add_right_eq_self (fun v => F (v,z)) (kick z.1 z.2)).le⟩
  exact Temporal.reverse hh

def aggregate (k : ℕ) (ν₀ T : ℝ) (f : Velocity → ℝ) (x : Velocity) :=
  ∫ p, received k ν₀ T f x p.1 p.2 ∂region

theorem aggregate_nn (hf : PositiveDensity f) (hT : 0 < T) (k : ℕ) (ν₀ : ℝ)
    (x : Velocity) : 0 ≤ aggregate k ν₀ T f x :=
  integral_nonneg fun _ => received_nn hf hT _ _ _ _ _

theorem aggregate_total (hf : LogSlice f c C a A L) (hT : 0 < T)
    (ht : Expected volume (target k ν₀ f) M) :
    Expected volume (aggregate k ν₀ T f) (size*M) ∧
      ∀ᵐ x, Integrable (Function.uncurry (received k ν₀ T f x)) region := by
  have hi := received_total hf hT ht
  exact ⟨⟨hi.integrable.integral_prod_left,(integral_prod _ hi.integrable).symm.trans_le hi.le⟩,
    hi.integrable.prod_right_ae⟩

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
