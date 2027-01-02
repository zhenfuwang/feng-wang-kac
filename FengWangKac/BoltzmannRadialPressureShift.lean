import FengWangKac.BoltzmannRadialPressureTurn
import FengWangKac.BoltzmannRadialPressureShell

/-! # A tilted conical section stays in a thickened annulus -/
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

def move (o : Velocity) (O : Orthogonal) (w : Velocity) := o + O (w-o)

theorem move_sub (o w : Velocity) (O : Orthogonal) : move o O w - o = O (w-o) := by
  rw [move,add_sub_cancel_left]

@[simp] theorem move_symm (O : Orthogonal) (o w : Velocity) :
    move o O (move o O.symm w) = w := by
  rw [move,move_sub,O.apply_symm_apply]; abel

theorem move_measure (O : Orthogonal) (o : Velocity) :
    MeasurePreserving (move o O) volume volume := by
  have hh := (measurePreserving_add_left volume o).comp
    (O.measurePreserving.comp (measurePreserving_add_right volume (-o)))
  simpa only [Function.comp_def,← sub_eq_add_neg,move] using hh

theorem Tilt.delay (ho : Tilt O d' ζ t) (hw : w ∈ shell x e θ r)
    (ht : 0 ≤ t) (hu : 256*t*size x o r ≤ r) :
    ‖move o O w - w‖ ≤ r/16 := by
  have hv : ‖w-o‖ ≤ 2 * size x o r := by
    refine (norm_sub_le_norm_sub_add_norm_sub w x o).trans ?_
    rw [norm_sub_rev w]
    unfold size
    linarith only [(mem_band.mp hw.1).2,norm_nonneg (x-o)]
  rw [show move o O w - w = O (w-o) - (w-o) by unfold move; abel]
  exact (ho.shift _).trans (by linarith only [hu,mul_le_mul_of_nonneg_left hv ht])

theorem in_band (hw : w ∈ shell x e θ r) (hh : ‖z-w‖ ≤ r/16) :
    z ∈ band x (r/2) (4*r) := by
  have h := abs_norm_sub_norm_le (x-w) (x-z)
  rw [show (x-w)-(x-z) = z-w by abel] at h
  obtain ⟨h₁,h₂⟩ := mem_band.mp hw.1
  rw [mem_band]
  constructor <;> linarith only [h₁,h₂,hh,(abs_le.mp h).1,(abs_le.mp h).2]

theorem still_large (h : size x o r/4 ≤ |⟪w-o,(ζ:Velocity)⟫_ℝ|)
    (hh : ‖z-w‖ ≤ r/16) :
    size x o r/8 ≤ |⟪z-o,(ζ:Velocity)⟫_ℝ| := by
  have hi := abs_real_inner_le_norm ((z-o)-(w-o)) (ζ:Velocity)
  rw [inner_sub_left,unit_norm,mul_one,show (z-o)-(w-o) = z-w by abel] at hi
  have hp := abs_sub_abs_le_abs_sub ⟪w-o,(ζ:Velocity)⟫_ℝ ⟪z-o,(ζ:Velocity)⟫_ℝ
  rw [abs_sub_comm] at hp
  linarith only [hp,h,hi,hh,size_ge x o r,norm_nonneg (z-w)]

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
