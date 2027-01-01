import FengWangKac.BoltzmannWindowMassScale
import FengWangKac.BoltzmannWindowMassFiber

/-! # A uniform leak from all velocity centers at the critical radius -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace WindowMass
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}

def reserve (R l ν₀ : ℝ) :=
  bandCost l 1 ν₀ * (2*(1+R))^ν₀ / (2*(1+R)^3)

theorem reserve_pos (hR : 0 < R) (hl : 0 < l) (ν₀ : ℝ) : 0 < reserve R l ν₀ := by
  have := bandCost_pos hl one_pos ν₀
  unfold reserve
  positivity

theorem Small.loss (h : Small f κ j δ d) (hf : Ready f γ R)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hj : 1 ≤ j) (hj' : j * ν₀ = 3)
    (hd : d ∈ Ioc (0:ℝ) 1) (hM : 0 < M) (he : M*d^3 = η*d^κ)
    (hp : 256*R*(2*(1+R))^3*δ ≤ η)
    (hh : Expected (full b γ).law (leak M f) B) :
    reserve R l ν₀ * d^(-ν₀) * tail M f ≤ B := by
  obtain ⟨hi,hv⟩ := disintegrate hf.density hh
  have hR := hf.radius
  rw [tail,← integral_const_mul]
  refine (integral_mono_ae ((excess_int hf.density hM.le).const_mul _) hi.integrable ?_).trans hi.le
  filter_upwards [hv] with v hy
  have hx := bracket_pos v
  obtain ⟨hr,hb',hz⟩ := width_bounds hR hj hd v
  have ha := angle_exit hf hb hM hr hb' (h.scale hR hd.1 hM he hp v) hz hy
  rw [width_cost hR hd.1 hj',retention] at ha
  unfold reserve
  field_simp
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (bracket v)^3)
  linarith only [ha]

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
