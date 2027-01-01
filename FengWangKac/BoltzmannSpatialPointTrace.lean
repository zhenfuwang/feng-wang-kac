import FengWangKac.BoltzmannSpatialPointFlat
import FengWangKac.BoltzmannSpatialPointSharp

/-! # Identifying the physical collision integral with the canonical flux representative -/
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

abbrev field (u : ℝ → Velocity → ℝ) (a : ℝ) := value (u a)

abbrev source (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (a : ℝ) :=
  Boltzmann.Q (full b γ) (field u a) (field u a)

theorem Regular.profiles (hl : S.Limit φ u) (hs : 0 ≤ s) (hd : δ ∈ Ioo (0:ℝ) 1)
    (h : Regular u s T δ) :
    ∃ M ≥ (1:ℝ), ∀ a ∈ Icc s T, Profile (field u a) M δ := by
  obtain ⟨K,hK⟩ := h
  refine ⟨budget f K,budget_one _ _,fun a ha => ?_⟩
  have ht := hs.trans ha.1
  exact make_profile hl ht ((hK _ ha).cont hd.1).measurable
    (value_ae (hl.density _ ht)) (hK _ ha) ⟨hd.1.le,hd.2⟩

theorem physical_eq (hl : S.Limit φ u) (ht : 0 ≤ t) :
    flux b γ (u t) =ᵐ[volume] source b γ u t := by
  rw [Viscosity.flux_eq]
  exact Q_congr _ (value_ae (hl.density t ht)).symm

theorem source_eq (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (ht : 0 ≤ t) (hp : Profile (field u t) M δ) (hd : ν₀ < δ) (x : Velocity) :
    value (flux b γ (u t)) x = source b γ u t x := by
  have he := physical_eq hl ht
  rw [congr_value he]
  exact Raw.continuous_value ((flux_signal hl ht).integrable.congr he)
    (collision_cont hp S.soft hb hd).continuousAt

theorem flux_flat (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (ht : 0 ≤ t) (hp : Profile (field u t) M δ) (hd : ν₀ < δ) (X : ℝ) :
    Flat (flux b γ (u t)) X (optimalFee γ ν₀ D M δ) Flow.radius (δ-ν₀) :=
  flat_of_modulus (flux_signal hl ht).integrable (physical_eq hl ht)
    (optimalFee_nn hb hd (hd.trans hp.exponent.2) hp.pos _) (sub_nonneg.mpr hd.le)
    (fun _ _ => sharp_holder hp S.soft hb hd) X

theorem field_limit (hl : S.Limit φ u) (ht : 0 ≤ t) (hp : Profile (field u t) M δ)
    (hd : 0 < δ) (x : Velocity) :
    Tendsto (fun r => mean r (u t) x) (𝓝[>] 0) (𝓝 (field u t x)) := by
  have hg : LocalMass.Controlled (field u t) (‖x‖+4) M δ :=
    ⟨fun y _ => ⟨hp.nonneg _,hp.upper _⟩,fun y _ z _ => hp.change y z⟩
  exact mean_limit (hl.density _ ht) hg hp.pos.le hd le_rfl

theorem field_deriv (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hd : ν₀ < δ) (hp : ∀ a ∈ Icc s T, Profile (field u a) M δ)
    (ha : a ∈ Ioo s T) (x : Velocity) :
    HasDerivAt (fun z => field u z x) (source b γ u a x) a := by
  have hv := hp a (Ioo_subset_Icc_self ha)
  have hc := optimalFee_nn hb hd (hd.trans hv.exponent.2) hv.pos γ
  have h₀ (t) (ht : t ∈ Ioo s T) := flux_flat hl hb (hs.trans ht.1.le)
    (hp t (Ioo_subset_Icc_self ht)) hd (‖x‖+2)
  rw [← source_eq hl hb (hs.trans ha.1.le) hv hd x]
  refine hasDerivAt_of_tendstoUniformlyOn (f := fun r z => mean r (u z) x)
    (g := fun z => field u z x) isOpen_Ioo
    (uniform_mean hl hs hc (sub_pos.mpr hd) h₀ le_rfl) ?_ ?_ ha
  · filter_upwards [self_mem_nhdsWithin] with r hr
    intro z hz
    exact (sample_deriv hl (hs.trans_lt hz.1) (probe_cone (mem_Ioi.mp hr)) x).div_const _
  exact fun z hz => field_limit hl (hs.trans hz.1.le)
    (hp z (Ioo_subset_Icc_self hz)) (hb.exponent.1.trans hd) x

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
