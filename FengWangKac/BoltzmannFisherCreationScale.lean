import FengWangKac.BoltzmannFisherCreationMaximum

/-! # Choosing the angular scale at a time-weighted maximum -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace FisherCreation
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}
open Fisher
variable {c₀ a₀ C₁ A₁ C₂ A₂ I₁ I₂ E₀ E₁ χ₁ τ₁ T₁ α₁ p₁ ρ₁ δ₁ d₂ G₁ : ℝ}
variable {F : ℝ → ℝ}

open UniformScore

theorem rescale (hν : 0 < ν₀) (ht : t ∈ Ioc (0:ℝ) 1)
    (hr : r ∈ Ioc (0:ℝ) (1/2)) (c₀ A₀ : ℝ) :
    ∃ ρ ∈ Ioc (0:ℝ) (1/2), ρ^ν₀ = r^ν₀*t ∧
      t^((8:ℝ)/ν₀)*remainder c₀ A₀ ρ = remainder c₀ A₀ r := by
  have ht' := ht.1
  have hr' := hr.1
  refine ⟨r*t^ν₀⁻¹,⟨by positivity,(mul_le_of_le_one_right hr'.le
    (Real.rpow_le_one ht'.le ht.2 (by positivity))).trans hr.2⟩,?_,?_⟩
  · rw [Real.mul_rpow hr'.le (by positivity),Real.rpow_inv_rpow ht'.le hν.ne']
  have hh : (t^ν₀⁻¹)^8 = t^((8:ℝ)/ν₀) := by
    rw [← Real.rpow_mul_natCast ht'.le]
    congr 1
    push_cast
    ring
  unfold UniformScore.remainder
  rw [mul_pow,hh]
  have hp : 0 < t^((8:ℝ)/ν₀) := by positivity
  field_simp

theorem absorb (hν : 0 < ν₀) (ht : t ∈ Ioc (0:ℝ) 1)
    (hr : r ∈ Ioc (0:ℝ) (1/2)) (hD : 0 ≤ D₀)
    (hc : K*r^ν₀ ≤ 1/(4*(8/ν₀))) (hd : t*D₀ ≤ 2*(8/ν₀)*I)
    (h : ∀ ρ ∈ Ioc (0:ℝ) (1/2), I ≤ K*ρ^ν₀*D₀ + remainder c₀ A₀ ρ*B) :
    t^((8:ℝ)/ν₀)*I ≤ 2*remainder c₀ A₀ r*B := by
  obtain ⟨ρ,hρ,he,hh⟩ := rescale hν ht hr c₀ A₀
  have h₁ : K*ρ^ν₀*D₀ ≤ I/2 := by
    rw [he,← mul_assoc,mul_assoc]
    refine (mul_le_mul_of_nonneg_right hc (mul_nonneg ht.1.le hD)).trans ?_
    have hp : 0 < 8/ν₀ := by positivity
    rw [one_div,inv_mul_le_iff₀ (by positivity : 0 < 4*(8/ν₀))]
    linarith only [hd]
  have ht' := ht.1
  have h₂ := mul_le_mul_of_nonneg_left (show I ≤ 2*remainder c₀ A₀ ρ*B by
    linarith only [h ρ hρ,h₁]) (by positivity : 0 ≤ t^(8/ν₀))
  linarith only [h₂,congrArg (fun x => x*B) hh]

end FisherCreation
end FengWangKac.Boltzmann.Continuation.Partial
