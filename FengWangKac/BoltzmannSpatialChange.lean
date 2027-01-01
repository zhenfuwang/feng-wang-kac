import FengWangKac.BoltzmannSpatialPairing

/-! # Interchanging the translation of a cone with the translation of the product -/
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

def shifted (γ r s : ℝ) (f : Velocity → ℝ) (x h : Velocity) (z : Spin × Velocity) :=
  (kernel γ f x z.1 z.2 - kernel γ f x z.1 (z.2+h)) *
    LocalMass.kick (cone r) x z.2 (Boltzmann.kick s z.1)

theorem change_meas (hf : Measurable f) (hr : 0 < r) (γ s : ℝ) (x h : Velocity) :
    Measurable (shifted γ r s f x h) := by
  have hm : Measurable (Function.uncurry (kernel γ f x)) :=
    (measurable_fst.fst.abs.pow_const _).mul ((hf.comp measurable_snd).mul
      ((hf.comp (continuous_partner continuous_snd continuous_fst).measurable).sub
        (hf.comp (continuous_partner continuous_const continuous_fst).measurable)))
  have hc := (probe_cone hr).cont
  have hk : Continuous (fun z : Spin × Velocity =>
      LocalMass.kick (cone r) x z.2 (Boltzmann.kick s z.1)) := by
    unfold LocalMass.kick
    fun_prop
  exact (hm.sub (hm.comp (measurable_fst.prodMk (measurable_snd.add measurable_const)))).mul hk.measurable

theorem cone_block (hr : 0 < r) (x v : Velocity) : |cone r (v-x)| ≤ block r x v := by
  by_cases hv : ‖v-x‖ ≤ 2*r
  · rw [block_one hv]
    exact (probe_cone hr).bound _
  rw [(probe_cone hr).zero _ (le_of_not_ge hv),abs_zero]
  exact block_nn _ _ _

theorem shifted_bound (hf : Profile f M δ) (hr : 0 < r) (hh : ‖h‖ ≤ r) (hγ : VerySoft γ)
    (x v : Velocity) (J : Spin) (s : ℝ) :
    |shifted γ r s f x h (J,v)| ≤ boundPair γ M δ r f x h partner (J,v) +
      boundPair γ M δ r f x h (fun y => Raw.mate y s) (glide s (J,v)) := by
  have he : |LocalMass.kick (cone r) x v (Boltzmann.kick s J)| ≤
      block r x (v+Boltzmann.kick s J) + block r x v :=
    (abs_sub _ _).trans (add_le_add (cone_block hr _ _) (cone_block hr _ _))
  rw [shifted,abs_mul]
  refine (mul_le_mul (kernel_shift hf hr hh hγ x v J) he (abs_nonneg _)
    (charge_nn hf hr _ _ _ _ _)).trans_eq ?_
  have hu : Raw.mate (v+Boltzmann.kick s J) s J = partner v J := by
    unfold Raw.mate partner
    abel
  simp only [boundPair,glide,hu]
  ring

theorem shifted_cost (hf : Profile f M δ) (hr : r ∈ Ioc (0:ℝ) 1) (hh : ‖h‖ ≤ r)
    (hγ : VerySoft γ) (hs : FoldAngle s) (x : Velocity) :
    Expected drive (fun z => |shifted γ r s f x h z|) (2*allowance γ M δ r * size r) := by
  have hi := boundPair_budget hf hr hh hγ (p := partner)
    (continuous_partner continuous_fst continuous_snd).measurable incoming_marginal x
  have hj := boundPair_budget hf hr hh hγ (p := fun y => Raw.mate y s)
    ((continuous_partner continuous_fst continuous_snd).sub
      (continuous_kick continuous_const continuous_snd)).measurable (fun v => outgoing_marginal v hs) x
  have hk : Expected drive
      (fun z => boundPair γ M δ r f x h (fun y => Raw.mate y s) (glide s z))
      (allowance γ M δ r * size r) :=
    ⟨(glide_preserving s).integrable_comp_of_integrable hj.integrable,
      (integral_preserving (glide_preserving s) hj.integrable.aestronglyMeasurable).trans_le hj.le⟩
  exact (((hi.add hk).mono (change_meas hf.measurable hr.1 γ s x h).abs
    (fun _ => abs_nonneg _) (fun z => shifted_bound hf hr.1 hh hγ x z.2 z.1 s))).trans
      (le_of_eq (by ring))

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
