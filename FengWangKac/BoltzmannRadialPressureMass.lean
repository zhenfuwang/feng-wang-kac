import FengWangKac.BoltzmannRadialPressurePacking

/-! # Mass of a conical annulus with finite angular distortion -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace RadialPressure
open AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O O₁ O₂ : Orthogonal} {ξ' ζ d' : Direction} {o z' : Velocity}

def Comparable (f : Velocity → ℝ) (o : Velocity) (D : ℝ) :=
  ∀ O : Orthogonal, ∀ᵐ v ∂volume, f (move o O v) ≤ D*f v

theorem radial {ρ' : ℝ → ℝ} (h : ∀ᵐ v ∂volume, f v = ρ' ‖v-o‖) :
    Comparable f o 1 := by
  intro O
  filter_upwards [h,(move_measure O o).quasiMeasurePreserving.ae h] with v hv hv'
  change f (move o O v) = _ at hv'
  rw [hv',hv,one_mul,move_sub,O.norm_map]

theorem copy_meas (hΩ : MeasurableSet Ω) (o : Velocity) (O : Orthogonal) :
    MeasurableSet (copy o O Ω) := (move_measure O.symm o).measurable hΩ

theorem Comparable.copy_bound (h : Comparable f o D) (hf : Density f)
    (hΩ : MeasurableSet Ω) (O : Orthogonal) :
    (∫ w in Ω, f w) ≤ D * ∫ w in copy o O Ω, f w := by
  have hp := move_measure O.symm o
  have hi := (hp.integrable_comp hf.measurable.aestronglyMeasurable).mpr hf.integrable
  have hm := integral_map (μ := volume) hp.measurable.aemeasurable
    (hf.measurable.indicator hΩ).aestronglyMeasurable
  rw [hp.map_eq,integral_indicator hΩ] at hm
  rw [hm,← integral_const_mul]
  have he : (fun v => Ω.indicator f (move o O.symm v)) =
      (copy o O Ω).indicator (f ∘ move o O.symm) := by
    funext v
    by_cases hv : move o O.symm v ∈ Ω
    · rw [indicator_of_mem hv,indicator_of_mem (show v ∈ copy o O Ω from hv)]; rfl
    rw [indicator_of_notMem hv,indicator_of_notMem (show v ∉ copy o O Ω from hv)]
  rw [he,integral_indicator (copy_meas hΩ _ _)]
  exact integral_mono_ae hi.integrableOn (hf.integrable.const_mul _).integrableOn
    (ae_restrict_of_ae (h O.symm))

theorem Comparable.packed (h : Comparable f o D) (hf : Density f) (hD : 0 ≤ D)
    (hr : 0 < r) (hθ : 0 < θ) (hu : θ ≤ 1/4)
    (ha : ‖x-o‖ ≤ r/4 ∨ 4*r ≤ ‖x-o‖) (hn : (n:ℝ)*32768*θ ≤ 1) (e : Direction) :
    n * (∫ w in shell x e θ r, f w) ≤ D*(∫ w in band x (r/2) (4*r), f w) := by
  obtain ⟨O,hO,hp⟩ := packing hr hθ hu ha hn e
  let Z := fun i => copy o (O i) (shell x e θ r)
  have hh : (⋃ i ∈ Finset.range n, Z i) ⊆ band x (r/2) (4*r) :=
    iUnion₂_subset fun i hi => hO i (Finset.mem_range.mp hi)
  have h₁ : (∫ w in (⋃ i ∈ Finset.range n, Z i), f w) ≤ ∫ w in band x (r/2) (4*r), f w :=
    setIntegral_mono_set hf.integrable.integrableOn
      (ae_of_all _ hf.nonneg) (Eventually.of_forall hh)
  rw [integral_biUnion_finset _ (fun _ _ => copy_meas (shell_meas _ _ _ _) _ _)
    hp (fun _ _ => hf.integrable.integrableOn)] at h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hD)
  rw [Finset.mul_sum]
  simpa using (Finset.sum_le_sum (s := Finset.range n) fun i _ =>
    h.copy_bound hf (shell_meas x e θ r) (O i))

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
