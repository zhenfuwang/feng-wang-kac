import FengWangKac.BoltzmannWindowMassExit

/-! # Calibrating the angular band against one weighted critical mass -/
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

/-- A single radius and a single velocity weight for all ball centers. -/
def Small (f : Velocity → ℝ) (κ j δ d : ℝ) : Prop :=
  ∀ v, (bracket v ^ j)^3 * (∫ y in closedBall v d, f y) ≤ δ * d^κ

def width (R j d : ℝ) (v : Velocity) := d / (2*(1+R) * bracket v^j)

theorem width_bounds (hR : 0 < R) (hj : 1 ≤ j) (hd : d ∈ Ioc (0:ℝ) 1) (v : Velocity) :
    0 < width R j d v ∧ 2 * width R j d v ≤ π/2 ∧
      2 * width R j d v * ((1+R)*bracket v) ≤ d := by
  have hx := bracket_pos v
  have hh := hd.1
  have hs : bracket v ≤ bracket v^j := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (bracket_ge_one v) hj
  have ht : 0 < width R j d v := by unfold width; positivity
  have hz : 2 * width R j d v * ((1+R)*bracket v) ≤ d := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity : 0 ≤ 2*width R j d v)) ?_
    exact le_of_eq (by unfold width; field_simp)
  refine ⟨ht,?_,hz⟩
  refine le_trans (le_mul_of_one_le_right (by positivity : 0 ≤ 2*width R j d v)
    (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1+R) (bracket_ge_one v))) ?_
  exact hz.trans (hd.2.trans (by linarith only [two_le_pi]))

theorem Small.scale (h : Small f κ j δ d) (hR : 0 < R) (hd : 0 < d)
    (hM : 0 < M) (he : M * d^3 = η * d^κ)
    (hp : 256*R*(2*(1+R))^3*δ ≤ η) (v : Velocity) :
    256*R*((∫ y in closedBall v d, f y)/M) ≤ (width R j d v)^3 := by
  have hx := bracket_pos v
  have hh := (mul_le_mul_of_nonneg_left (h v)
    (by positivity : 0 ≤ 256*R*(2*(1+R))^3)).trans
    ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ d^κ)))
  rw [← he] at hh
  rw [width,div_pow,mul_pow]
  field_simp
  linarith only [hh]

theorem width_cost (hR : 0 < R) (hd : 0 < d) (hj : j * ν₀ = 3) (v : Velocity) :
    (width R j d v)^(-ν₀) = d^(-ν₀) * (2*(1+R))^ν₀ * (bracket v)^3 := by
  have hx := bracket_pos v
  rw [width,Real.div_rpow hd.le (by positivity),Real.rpow_neg (by positivity :
    0 ≤ 2*(1+R) * bracket v^j),div_inv_eq_mul,
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hx.le,hj,Real.rpow_ofNat]
  ring

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
