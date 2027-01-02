import FengWangKac.BoltzmannRadialPressureTurn

/-! # Disjointness of thin strips after a separated family of tilts -/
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

def slope (θ r M : ℝ) (i : ℕ) := i * 128 * θ * r / M

theorem slope_bounds (hθ : 0 < θ) (h : (n:ℝ)*32768*θ ≤ 1) (hr : 0 < r)
    (hm : r ≤ M) (hi : i < n) :
    0 ≤ slope θ r M i ∧ slope θ r M i ≤ 1 ∧ 256*slope θ r M i*M ≤ r := by
  have hM := hr.trans_le hm
  have hl : (i:ℝ) ≤ n := by exact_mod_cast hi.le
  have hx : 256*slope θ r M i*M ≤ r := by
    unfold slope
    rw [mul_assoc,div_mul_cancel₀ _ hM.ne']
    linarith only [mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl
        (by norm_num : (0:ℝ) ≤ 32768)) hθ.le).trans h) hr.le]
  exact ⟨by unfold slope; positivity,le_of_mul_le_mul_right (by linarith only [hx,hm,hM]) hM,hx⟩

theorem apart {j : ℕ} (hij : i < j) (hθ : 0 < θ) (hr : 0 < r)
    (hm : 0 < M) (hy : M/8 ≤ |Y|)
    (hi : |X+slope θ r M i*Y| ≤ 4*r*θ) (hj : |X+slope θ r M j*Y| ≤ 4*r*θ) :
    False := by
  have hl : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  have hh : 128*θ*r/M ≤ slope θ r M j - slope θ r M i := by
    unfold slope
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hm.le
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ θ*r by positivity)]
  have hp := abs_sub (X+slope θ r M j*Y) (X+slope θ r M i*Y)
  rw [show X+slope θ r M j*Y - (X+slope θ r M i*Y) =
    (slope θ r M j-slope θ r M i)*Y by ring,abs_mul,
      abs_of_nonneg ((by positivity : 0 ≤ 128*θ*r/M).trans hh)] at hp
  have hv := mul_le_mul hh hy (by positivity) ((by positivity : 0 ≤ 128*θ*r/M).trans hh)
  rw [show 128*θ*r/M*(M/8) = 16*r*θ by field_simp; ring] at hv
  linarith only [hv,hp,hi,hj,mul_pos hr hθ]

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
