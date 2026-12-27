import FengWangKac.SharpGroupEnvelope
import FengWangKac.Kernel

/-!
# Scaling first and last moments to the group size
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace
namespace FengWangKac.Sharp.DualFlux
open Ghost Rosenthal

variable {v w z p u : Velocity}

variable {N n r : ℕ} {A C D : ℝ}

def envelopeFactor (A C : ℝ) (r : ℕ) := max 1 (max A (4^(r-1)*C))

theorem envelopeFactor_pos (A C : ℝ) (r : ℕ) :
    0 < envelopeFactor A C r := zero_lt_one.trans_le (le_max_left _ _)

theorem envelope_of_moments {g : Velocity → ℝ} {μ : Measure Velocity}
    (ht : Test g) (hp : ∀ w, 0 ≤ g w)
    (hn : N ≤ 4*n) (hr : 0 < r) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (h₁ : (∫ w, g w ∂μ) ≤ A * D)
    (h₂ : (∫ w, g w ^ r ∂μ) ≤ C * (N:ℝ)^(r-1) * D^r) :
    Envelope μ n r g (envelopeFactor A C r * D) := by
  let M := envelopeFactor A C r
  have hm : 1 ≤ M := le_max_left _ _
  have hm₁ : A ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hm₂ : 4^(r-1)*C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨ht,hp,mul_nonneg (zero_le_one.trans hm) hd,
    h₁.trans (mul_le_mul_of_nonneg_right hm₁ hd),?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_sub_one] at h₂ hm₂
  have hn' : (N:ℝ) ≤ 4*n := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ) * (C * (4*(n:ℝ))^s * D^(s+1)) :=
      mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn' s) hc)
          (by positivity))) (by positivity)
    _ = ((n:ℝ)*D)^(s+1) * (4^s*C) := by ring
    _ ≤ ((n:ℝ)*D)^(s+1) * M^(s+1) :=
      mul_le_mul_of_nonneg_left
        (hm₂.trans (le_self_pow₀ hm (Nat.succ_ne_zero s))) (by positivity)
    _ = _ := by rw [← mul_pow,Nat.succ_eq_add_one]; unfold M; ring

end FengWangKac.Sharp.DualFlux
