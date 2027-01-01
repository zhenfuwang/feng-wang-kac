import FengWangKac.BoltzmannWindowMassParameters

/-! # Matching the angular time scale across consecutive density levels -/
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

def rad (η h M : ℝ) := (η/M)^(1/h:ℝ)

theorem rad_pos (hη : 0 < η) (hM : 0 < M) (h : ℝ) : 0 < rad η h M := by
  unfold rad
  positivity

theorem rad_zero (hη : 0 < η) (hh : 0 < h) :
    Tendsto (rad η h) atTop (𝓝 0) := by
  have ha := (tendsto_rpow_neg_atTop (by positivity : 0 < 1/h)).const_mul (η^(1/h:ℝ))
  rw [mul_zero] at ha
  apply ha.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with M hM
  rw [rad,Real.div_rpow hη.le hM.le,Real.rpow_neg hM.le]
  exact (div_eq_mul_inv _ _).symm

theorem rad_level (hη : 0 < η) (hM : 0 < M) (hh : 0 < h) (he : h + κ = 3) :
    M*(rad η h M)^3 = η*(rad η h M)^κ := by
  have hr := rad_pos hη hM h
  rw [← Real.rpow_natCast,show ((3:ℕ):ℝ) = h + κ by push_cast; exact he.symm,
    Real.rpow_add hr,← mul_assoc]
  congr 1
  rw [rad,← Real.rpow_mul (by positivity : 0 ≤ η/M),div_mul_cancel₀ _ hh.ne',Real.rpow_one,
    mul_div_cancel₀ _ hM.ne']

def ratio (h ν₀ : ℝ) := (2:ℝ)^(ν₀/h)

theorem ratio_gt (hh : 0 < h) (hn : 0 < ν₀) : 1 < ratio h ν₀ :=
  Real.one_lt_rpow (by norm_num) (by positivity)

theorem twice (hη : 0 < η) (hM : 0 < M) (h ν₀ : ℝ) :
    (rad η h (M/2))^ν₀ = ratio h ν₀ * (rad η h M)^ν₀ := by
  unfold ratio rad
  rw [show η/(M/2) = 2*(η/M) by ring,Real.mul_rpow (by norm_num) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)),
    one_div,inv_mul_eq_div]

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
