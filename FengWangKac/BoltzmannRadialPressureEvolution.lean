import FengWangKac.BoltzmannRadialPressureOperator
import FengWangKac.BoltzmannRadialPressureSecond
import FengWangKac.BoltzmannRadialPressureMass

/-! # Propagation of every initial orthogonal symmetry to each regularized evolution -/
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

open Decay

theorem path_move (hu : Appendix.Path b γ u T L) (o : Velocity) (O : Orthogonal) :
    Appendix.Path b γ (fun t => u t ∘ move o O) T (L * factor o ^ (2*4)) := by
  refine ⟨hu.time,fun t ht => second_move _ _ (hu.second t ht),
    fun t ht v => hu.nonneg t ht _,fun v => hu.continuous _,fun v t ht => ?_⟩
  have hm := (hu.second _ (Ioo_subset_Icc_self ht)).continuous.measurable
  have he := hu.equation (move o O v) t ht
  rw [collision_move hm hm] at he
  exact he

theorem preserve (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (he : u 0 ∘ move o O =ᵐ[volume] u 0) (ht : t ∈ Icc 0 T) :
    u t ∘ move o O = u t := by
  have h := regular_path hu hb hγ
  apply path_unique (path_move h o O) h hb hγ _ ht
  exact Measure.eq_of_ae_eq he ((hu.initial.continuous).comp (by unfold move; fun_prop))
    hu.initial.continuous

theorem path_invariant (S : Scheme b γ f) (he : f ∘ move o O =ᵐ[volume] f)
    (n : ℕ) (ht : 0 ≤ t) : S.path n t ∘ move o O = S.path n t := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t ht
  obtain ⟨_,_,_,_,hb,_⟩ := S.angular n
  exact preserve hu hb.folded (S.kinetic n) (by rwa [S.initial]) (right_mem_Icc.mpr ht)

theorem limit_invariant (hl : S.Limit φ u) (he : f ∘ move o O =ᵐ[volume] f)
    (ht : 0 ≤ t) : u t ∘ move o O =ᵐ[volume] u t := by
  have hp := hl.pointwise t ht
  filter_upwards [hp,(move_measure O o).quasiMeasurePreserving.ae hp] with v hv hw
  have hh : (fun i => S.path (φ i) t (move o O v)) = (fun i => S.path (φ i) t v) := by
    funext i
    exact congrFun (path_invariant S he (φ i) ht) v
  rw [← hh] at hv
  exact tendsto_nhds_unique hw hv

theorem symmetry (hl : S.Limit φ u) (h : Comparable f o 1) (ht : 0 ≤ t) :
    Comparable (u t) o 1 := by
  intro O
  have he : f ∘ move o O =ᵐ[volume] f := by
    filter_upwards [h O,(move_measure O o).quasiMeasurePreserving.ae (h O.symm)] with v hv hw
    change f (move o O.symm (move o O v)) ≤ 1*f (move o O v) at hw
    rw [show move o O.symm (move o O v) = v from move_symm O.symm o v,one_mul] at hw
    rw [one_mul] at hv
    exact le_antisymm hv hw
  filter_upwards [limit_invariant hl he ht] with v hv
  rw [one_mul]
  exact hv.le

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
