import FengWangKac.BoltzmannRadialPressureShift
import FengWangKac.BoltzmannRadialPressureSeparation

/-! # Packing rotated copies of a bicone annulus -/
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

def copy (o : Velocity) (O : Orthogonal) (Ω : Set Velocity) :=
  move o O.symm ⁻¹' Ω

theorem packing (hr : 0 < r) (hθ : 0 < θ) (hu : θ ≤ 1/4)
    (ha : ‖x-o‖ ≤ r/4 ∨ 4*r ≤ ‖x-o‖) (hn : (n:ℝ)*32768*θ ≤ 1) (e : Direction) :
    ∃ O : ℕ → Orthogonal,
      (∀ i < n, copy o (O i) (shell x e θ r) ⊆ band x (r/2) (4*r)) ∧
      (Finset.range n : Set ℕ).PairwiseDisjoint (fun i => copy o (O i) (shell x e θ r)) := by
  let M := size x o r
  have hm : r ≤ M := size_ge _ _ _
  have hM := hr.trans_le hm
  obtain ⟨d',hd,he⟩ := normal (x-o) e
  obtain ⟨ζ,hz⟩ := large hr hu ha e
  choose O hO using fun i : ℕ => tilt_exists d' ζ
    (by unfold slope; positivity : 0 ≤ slope θ r M i)
  have hh (i : ℕ) (hi : i < n) (z : Velocity) (hw : z ∈ copy o (O i) (shell x e θ r)) :
      z ∈ band x (r/2) (4*r) ∧ M/8 ≤ |⟪z-o,(ζ:Velocity)⟫_ℝ| ∧
      |⟪z-o,(d':Velocity)⟫_ℝ + slope θ r M i*⟪z-o,(ζ:Velocity)⟫_ℝ| ≤ 4*r*θ := by
    obtain ⟨ht,ht',ht₀⟩ := slope_bounds hθ hn hr hm hi
    change move o (O i).symm z ∈ shell x e θ r at hw
    have hh := (hO i).delay hw ht ht₀
    rw [move_symm] at hh
    refine ⟨in_band hw hh,still_large (hz _ hw) hh,?_⟩
    have hv := (hO i).strip ht ht' (thin hd he hw.2 hθ.le (mem_band.mp hw.1).2)
    rwa [← move_sub,move_symm] at hv
  refine ⟨O,fun i hi z hz' => (hh i hi z hz').1,?_⟩
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro z hi' hj'
  obtain ⟨_,h₁,h₂⟩ := hh i (Finset.mem_range.mp hi) z hi'
  have h₃ := (hh j (Finset.mem_range.mp hj) z hj').2.2
  rcases lt_or_gt_of_ne hij with h|h
  · exact apart h hθ hr hM h₁ h₂ h₃
  exact apart h hθ hr hM h₁ h₃ h₂

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
