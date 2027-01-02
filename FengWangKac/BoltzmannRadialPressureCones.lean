import FengWangKac.BoltzmannRadialPressureSum

/-! # Vanishing angular concentration for uniformly comparable rotations around moving centers -/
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

def Uniform (u : ℝ → Velocity → ℝ) (s T : ℝ) :=
  ∃ D > (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioc s T), ∃ o, Comparable (u t) o D

theorem Uniform.of_radial
    (h : ∀ᵐ t ∂volume.restrict (Ioc s T), ∃ o : Velocity, ∃ ρ : ℝ → ℝ,
      ∀ᵐ v ∂volume, u t v = ρ ‖v-o‖) : Uniform u s T := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [h] with t ht
  obtain ⟨o,ρ,hρ⟩ := ht
  exact ⟨o,radial hρ⟩

theorem Uniform.cones (h : Uniform u s T) (hk : 0 < κ) (hk' : κ < 3)
    (hm : ∀ t ∈ Icc s T, Mass (u t) κ K) (hK : 1 ≤ K) :
    Cones u s T κ := by
  obtain ⟨D,hD,hd⟩ := h
  have hp := cost_pos hD κ
  intro δ hδ
  obtain ⟨a,ha,h₀⟩ := (eventually_mem_nhdsWithin.and
    (small_cost (sub_pos.mpr hk') hδ (3*cost D κ))).exists
  change 0 < a at ha
  refine ⟨min a (1/65536),by positivity,fun θ hθ => ?_⟩
  obtain ⟨hu,hu'⟩ := le_min_iff.mp hθ.2
  have hθ₀ := hθ.1
  have h₁ : 3*cost D κ*θ ≤ δ*θ^(κ-2) := by
    have hh := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hθ₀.le hu
      (sub_nonneg.mpr hk'.le)) (by positivity : 0 ≤ 3*cost D κ)).trans h₀
    have hv := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ θ^(κ-2))
    rwa [mul_assoc (3*cost D κ),← Real.rpow_add hθ₀,show 3-κ+(κ-2) = 1 by ring,
      Real.rpow_one] at hv
  refine ⟨2^κ + (cost D κ*θ+32)*(K*2^κ),by positivity,fun R hR => ?_⟩
  filter_upwards [hd,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  obtain ⟨o,ho⟩ := ht
  have hmass := hm t (Ioc_subset_Icc_self ht')
  intro x e
  exact (ho.pressure hmass hD hk hθ₀ hu' x e hR).trans
    (add_le_add (mul_le_mul_of_nonneg_right h₁
      (integral_nonneg (outer_nonneg hmass.density x κ R))) le_rfl)

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
