import FengWangKac.BoltzmannHSUgArithmetic

/-! # Polynomial bounds for all velocity differences of the bilinear collision operator -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
theorem Shape.gap (hf : Shape (2*k) 2 L₁ f₁) (hf' : Shape (2*k) 2 L₂ f₂)
    (hg : Shape (2*k) 2 M₁ g₁) (hg' : Shape (2*k) 2 M₂ g₂)
    (hb : b.Folded) (hγ : VerySoft γ) (hk : 4 ≤ k)
    (hu : Shape (2*k) 2 A (f₁-f₂)) (hv : Shape (2*k) 2 B (g₁-g₂)) :
    collision (full b γ) f₁ g₁ - collision (full b γ) f₂ g₂ =
      collision (full b γ) (f₁-f₂) g₁ + collision (full b γ) f₂ (g₁-g₂) :=
  funext fun v => collision_sub hb hγ (fun _ => le_rfl) hk
    hf.second hf'.second hg.second hg'.second hu.second hv.second v

theorem Shape.product_rule (hf : Shape (2*k) 3 L f) (hg : Shape (2*k) 3 M g)
    (hb : b.Folded) (hγ : VerySoft γ) (hk : 4 ≤ k) (hx : ‖x‖ ≤ 1) :
    inc x (collision (full b γ) f g) =
      collision (full b γ) (inc x f) (Decay.translate x g) +
      collision (full b γ) f (inc x g) := by
  have hf' := hf.mono le_rfl (show 2 ≤ 3 by decide) le_rfl
  have hg' := hg.mono le_rfl (show 2 ≤ 3 by decide) le_rfl
  funext v
  rw [inc,slide_collision]
  exact congrFun ((hf'.shift hx).gap hf' (hg'.shift hx) hg' hb hγ hk
    (hf.step hx) (hg.step hx)) v

def fee (b : Angular) (γ : ℝ) (k d : ℕ) :=
  Decay.price k b γ * (2^(2*k)+1)^d

theorem fee_nonneg (b : Angular) (γ : ℝ) (k d : ℕ) : 0 ≤ fee b γ k d :=
  mul_nonneg (Decay.price_nonneg _ _ _) (by positivity)

theorem Shape.bilinear_size (hf : Shape (2*k) (d+2) L f) (hg : Shape (2*k) (d+2) M g)
    (hb : b.Folded) (hγ : VerySoft γ) (hk : 4 ≤ k) :
    Size k (L*M*fee b γ k d) (collision (full b γ) f g) := by
    intro v
    have hi := hf.second.collision_bound hg.second hb hγ (fun _ => le_rfl) hk v
    exact hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (Decay.price_nonneg _ _ _)
        (one_le_pow₀ (le_add_of_nonneg_left (by positivity))))
      (mul_nonneg hf.nonneg hg.nonneg)) (tail_pos _ _).le)

theorem Shape.bilinear (hf : Shape (2*k) (d+2) L f) (hg : Shape (2*k) (d+2) M g)
    (hb : b.Folded) (hγ : VerySoft γ) (hk : 4 ≤ k) :
    Shape k d (L*M*fee b γ k d) (collision (full b γ) f g) := by
  induction d generalizing f g L M with
  | zero =>
    intro xs hw hn v
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    rw [he,branch,factor,mul_one]
    exact hf.bilinear_size hg hb hγ hk v
  | succ d ih =>
    refine of_step (hf.bilinear_size hg hb hγ hk) fun ⦃x⦄ hx => ?_
    have hf' := hf.mono le_rfl (show 3 ≤ d+1+2 by omega) le_rfl
    have hg' := hg.mono le_rfl (show 3 ≤ d+1+2 by omega) le_rfl
    rw [hf'.product_rule hg' hb hγ hk hx]
    have h₀ := hf.mono le_rfl (show d+2 ≤ d+1+2 by omega) le_rfl
    have h₁ := hg.mono le_rfl (show d+2 ≤ d+1+2 by omega) le_rfl
    have h₂ := ih (hf.step hx) (h₁.shift hx)
    have h₃ := ih h₀ (hg.step hx)
    exact (h₂.add h₃).mono le_rfl le_rfl (le_of_eq (by unfold fee; rw [pow_succ]; ring))

end Appendix.ClassicalUpgrade.HigherOrder.Spacetime
end FengWangKac.Boltzmann
