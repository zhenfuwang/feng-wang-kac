import FengWangKac.BoltzmannFreeConePulse

/-! # A radius-dependent barrier absorbing arbitrary coarse scales -/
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
namespace FreeCone
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}


variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}

def wall (X α r : ℝ) := 1+X*r^α

theorem wall_ge (hX : 0 < X) (hr : 0 < r) (α : ℝ) : 1 ≤ wall X α r :=
  le_add_of_nonneg_right (by positivity)

theorem coarse (hl : S.Limit φ u)
    (hn : 0 < ν₀) (hk : 0 < κ) (hα : 0 < α) (hη : η ≤ 1)
    (hH : 0 < H) (hH₀ : H₀ ≤ H/2 * 2^ν₀)
    (ha : 0 < a) (hX : 0 < X) (hx : X*a^(κ+α) = 1)
    (hr : 0 < r) (ht : T-H₀*r^ν₀ ≤ t) (ht' : t ≤ T) (hp : 0 ≤ t)
    (h : ∀ s ∈ Icc (2*r) a, ∀ z ∈ Icc (T-H/2*s^ν₀) T,
      CapMass.path u s z ≤ η*wall X α s*s^κ) :
    CapMass.Growth (u t) (2*r) (wall X α r*r^(-α)) (κ+α) := by
  intro s hs hs' hu
  have he : wall X α r * r^(-α) = r^(-α)+X := by
    unfold wall
    rw [add_mul,one_mul,mul_assoc,← Real.rpow_add hr,add_neg_cancel,Real.rpow_zero,mul_one]
  rw [he]
  rcases le_total s a with h₁ | h₁
  · have ht₀ : T-H/2*s^ν₀ ≤ t := by
      apply le_trans _ ht
      apply sub_le_sub_left
      refine (mul_le_mul_of_nonneg_right hH₀ (by positivity : 0 ≤ r^ν₀)).trans ?_
      rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hs' hn.le) (by positivity)
    have hm := wall_ge hX hs α
    refine (h s ⟨hs',h₁⟩ t ⟨ht₀,ht'⟩).trans
      ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (zero_le_one.trans hm) hη)
        (by positivity)).trans ?_)
    have he' : wall X α s*s^κ = (s^(-α)+X)*s^(κ+α) := by
      unfold wall
      rw [Real.rpow_add hs,Real.rpow_neg hs.le]
      field_simp
    rw [he']
    exact mul_le_mul_of_nonneg_right (add_le_add_right
      (Real.rpow_le_rpow_of_nonpos hr (by linarith : r ≤ s) (neg_nonpos.mpr hα.le)) _)
      (by positivity)
  refine (path_le hl hs hu hp).trans ?_
  rw [← hx]
  exact mul_le_mul (le_add_of_nonneg_left (by positivity))
    (Real.rpow_le_rpow ha.le h₁ (add_pos hk hα).le) (by positivity) (by positivity)

end FreeCone
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
