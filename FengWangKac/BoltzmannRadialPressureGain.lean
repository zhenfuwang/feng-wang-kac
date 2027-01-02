import FengWangKac.BoltzmannRadialPressureMass
import FengWangKac.BoltzmannRadialPressureLower

/-! # Linear angular decay in the exterior layers separated from the radial center -/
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

theorem copies (hθ : 0 < θ) (hu : θ ≤ 1/65536) :
    ∃ n : ℕ, (n:ℝ)*32768*θ ≤ 1 ∧ 1 ≤ (n:ℝ)*65536*θ := by
  let t := 1/(32768*θ)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t*(32768*θ) = 1 := div_mul_cancel₀ _ (by positivity)
  have h₁ := mul_le_mul_of_nonneg_right (Nat.floor_le ht.le) (by positivity : 0 ≤ 32768*θ)
  have h₂ := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one t).le (by positivity : 0 ≤ 32768*θ)
  refine ⟨⌊t⌋₊,?_⟩
  constructor <;> linarith only [h₁,h₂,hu,ht']

def cost (D κ : ℝ) := 65536*D*4^κ

theorem cost_pos (hD : 0 < D) (κ : ℝ) : 0 < cost D κ := by
  unfold cost
  positivity

def triple (f : Velocity → ℝ) (x : Velocity) (κ r : ℝ) :=
  tail f x κ (r/2) + tail f x κ r + tail f x κ (2*r)

theorem triple_step (f : Velocity → ℝ) (x : Velocity) (κ r : ℝ) :
    triple f x κ r - triple f x κ (2*r) =
      tail f x κ (r/2) - tail f x κ (4*r) := by
  unfold triple
  rw [show 2*r/2 = r by ring,show 2*(2*r) = 4*r by ring]
  ring

theorem Comparable.step (h : Comparable f o D) (hf : Density f) (hD : 0 < D)
    (hk : 0 < κ) (hr : 0 < r) (hθ : 0 < θ) (hu : θ ≤ 1/65536)
    (ha : ‖x-o‖ ≤ r/4 ∨ 4*r ≤ ‖x-o‖) (e : Direction) :
    part f x e κ θ r - part f x e κ θ (2*r) ≤
      cost D κ*θ*(triple f x κ r - triple f x κ (2*r)) := by
  obtain ⟨n,hn,hn'⟩ := copies hθ hu
  have hv := h.packed hf hD.le hr hθ (by linarith) ha hn e
  have hp := (layer_bounds hf hk (by positivity : 0 < r/2) (by linarith : r/2 ≤ 4*r) x).1
  rw [triple_step]
  refine (part_le hf hk hr x e θ).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hp (mul_pos (cost_pos hD κ) hθ).le))
  have h₁ := mul_le_mul_of_nonneg_right hn'
    (show 0 ≤ ∫ w in shell x e θ r, f w from integral_nonneg hf.nonneg)
  have h₂ := mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 65536*θ)
  have hh : (∫ w in shell x e θ r, f w) ≤ 65536*θ*D*(∫ w in band x (r/2) (4*r), f w) := by
    linarith only [h₁,h₂]
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ r^(-κ))).trans_eq ?_
  rw [cost,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
  field_simp

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
