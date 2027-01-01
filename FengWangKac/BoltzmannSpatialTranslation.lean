import FengWangKac.BoltzmannSpatialTax

/-! # The translated support and the change of velocity at fixed spin -/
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

def glide (s : ℝ) (z : Spin × Velocity) := (z.1,z.2+Boltzmann.kick s z.1)

theorem glide_preserving (s : ℝ) :
    MeasurePreserving (glide s) ((spinLaw 0).prod volume) ((spinLaw 0).prod volume) := by
  have hm : Measurable (Function.uncurry fun J : Spin => fun v : Velocity =>
      v+Boltzmann.kick s J) :=
    measurable_snd.add (continuous_kick continuous_const continuous_fst).measurable
  exact (MeasurePreserving.id (spinLaw 0)).skew_product
    (g := fun J v => v+Boltzmann.kick s J) hm
    (ae_of_all _ fun J => (measurePreserving_add_right volume (Boltzmann.kick s J)).map_eq)

theorem glide_both (h : Expected ((spinLaw 0).prod volume) F K) (s : ℝ) :
    Expected ((spinLaw 0).prod volume) (fun z => F z + F (glide s z)) (K+K) :=
  h.add ⟨(glide_preserving s).integrable_comp_of_integrable h.integrable,
    (integral_preserving (glide_preserving s) h.integrable.aestronglyMeasurable).trans_le h.le⟩

theorem two_sides (hf : Profile f M δ) (hp : Probe r ψ) (hs : FoldAngle s)
    (hγ : VerySoft γ) (hR : R ∈ Ioc (0:ℝ) 1) (hq : q ∈ Icc δ 1)
    (hJ : 0 < |J.1|) (x v : Velocity) :
    error γ s ψ f x (J,v) ≤ tax γ M δ q R r s f x (J,v) +
      tax γ M δ q R r s f x (glide s (J,v)) := by
  have hn := tax_nn (γ := γ) (δ := δ) (q := q) (f := f) (x := x)
    hf.pos hp.radius hs hR.1
  have hb (y : Velocity) (hy : ‖y-x‖ ≤ 2*r)
      (he : R ≤ |J.1| → error γ s ψ f x (J,v) ≤ fee γ R r s f x y J) :
      error γ s ψ f x (J,v) ≤ tax γ M δ q R r s f x (J,y) := by
    simp only [tax,block_one hy,one_mul]
    rcases lt_or_ge |J.1| R with h|h
    · exact (short_error hf hp hs hR.1 hq hJ h x v γ).trans
        (le_add_of_nonneg_right (fee_nn hp.radius hR.1 hs))
    exact (he h).trans (le_add_of_nonneg_left (short_nn hf.pos hp.radius hs hR.1))
  by_cases h₁ : ‖v-x‖ ≤ 2*r
  · exact (hb v h₁ (fun hd => incoming hγ hR hs hp hd f x v)).trans
      (le_add_of_nonneg_right (hn _))
  by_cases h₂ : ‖v+Boltzmann.kick s J-x‖ ≤ 2*r
  · exact (hb _ h₂ (fun hd => outgoing_cost hγ hR hs hp hd f x v)).trans
      (le_add_of_nonneg_left (hn _))
  refine le_trans ?_ (add_nonneg (hn _) (hn _))
  simp only [error,LocalMass.kick,hp.zero _ (le_of_not_ge h₁),hp.zero _ (le_of_not_ge h₂),
    sub_self,abs_zero,mul_zero,zero_mul,le_refl]

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
