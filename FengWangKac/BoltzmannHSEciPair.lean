import FengWangKac.BoltzmannHSEciTranslation

/-! # Scale separation for continuity of fixed-angle exchanges -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical

namespace Flow

namespace Raw
variable {J : Spin} {F₁ : Spin → ℝ}
theorem loss_move (hg : Patch g X M) (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X)
    (hd : ‖x-y‖ ≤ 1) (w : Velocity) :
    √‖x-y‖ * |g x*g w-g y*g (w-(x-y))| ≤ M * accent g (x-y) w := by
  have he := abs_sub_le (g x*g w) (g y*g w) (g y*g (w-(x-y)))
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (hg.nonneg w),
    abs_of_nonneg (hg.nonneg y)] at he
  have hh := hg.control.2 x (by linarith) y (by linarith)
  rw [← Real.sqrt_eq_rpow] at hh
  refine (mul_le_mul_of_nonneg_left (he.trans
    (add_le_add (mul_le_mul_of_nonneg_right hh (hg.nonneg w))
      (mul_le_mul_of_nonneg_right (hg.control.1 y (by linarith)).2 (abs_nonneg _))))
      (sqrt_nonneg _)).trans ?_
  have hr : √‖x-y‖ ≤ 1 := (Real.sqrt_le_left zero_le_one).mpr (by simpa)
  have hm := hg.pos
  have hw := mul_nonneg (hg.pos.le) (abs_nonneg (g w-g (w-(x-y))))
  have hp := mul_nonneg (norm_nonneg (x-y))
    (add_nonneg (pow_nonneg (hg.nonneg w) 3) (pow_nonneg (hg.nonneg (w-(x-y))) 3))
  unfold accent
  linarith only [mul_le_of_le_one_left hw hr,mul_nonneg hm.le hp,
    congrArg (fun z : ℝ => z*M*g w) (Real.sq_sqrt (norm_nonneg (x-y)))]

theorem near_move (hg : Patch g X M) (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X)
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    |g (x+z)*g (x+w)-g (y+z)*g (y+w)| ≤ 2*M^2*√‖x-y‖ := by
  have h₁ : ‖x+z‖ ≤ X+2 := by linarith [norm_add_le x z]
  have h₂ : ‖x+w‖ ≤ X+2 := by linarith [norm_add_le x w]
  have h₃ : ‖y+z‖ ≤ X+2 := by linarith [norm_add_le y z]
  have h₄ : ‖y+w‖ ≤ X+2 := by linarith [norm_add_le y w]
  have he := abs_sub_le (g (x+z)*g (x+w)) (g (y+z)*g (x+w)) (g (y+z)*g (y+w))
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (hg.nonneg _),
    abs_of_nonneg (hg.nonneg _)] at he
  have h₅ := hg.control.2 _ h₁ _ h₃
  have h₆ := hg.control.2 _ h₂ _ h₄
  rw [add_sub_add_right_eq_sub,← Real.sqrt_eq_rpow] at h₅ h₆
  have hm := hg.pos
  exact he.trans ((add_le_add
    (mul_le_mul h₅ (hg.control.1 _ h₂).2 (hg.nonneg _) (by positivity))
    (mul_le_mul (hg.control.1 _ h₃).2 h₆ (abs_nonneg _) hm.le)).trans
      (le_of_eq (by ring)))

def payment (g : Velocity → ℝ) (M : ℝ) (x y : Velocity) (s : ℝ) (J : Spin) :=
  2 * (accent g (x-y) (jolt x s J) + accent g (x-y) (mate x s J)) +
  M * accent g (x-y) (partner x J)

theorem payment_nn (hg : Patch g X M) (x y : Velocity) (s : ℝ) (J : Spin) :
    0 ≤ payment g M x y s J :=
  add_nonneg (mul_nonneg zero_le_two (add_nonneg (accent_nn hg.toDensity _ _)
    (accent_nn hg.toDensity _ _))) (mul_nonneg hg.pos.le (accent_nn hg.toDensity _ _))

theorem remote_move (hg : Patch g X M) (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X)
    (hd : ‖x-y‖ ≤ 1) (s : ℝ) (J : Spin) :
    √‖x-y‖ * |Decay.spinChange g x s J - Decay.spinChange g y s J| ≤
      payment g M x y s J := by
  have h₁ := gain_move hg.toDensity (jolt x s J) (mate x s J) (x-y)
  have h₂ := loss_move hg hx hy hd (partner x J)
  rw [show jolt x s J-(x-y) = jolt y s J by unfold jolt; abel,
    show mate x s J-(x-y) = mate y s J by unfold mate partner; abel] at h₁
  rw [show partner x J-(x-y) = partner y J by unfold partner; abel] at h₂
  have he : Decay.spinChange g x s J - Decay.spinChange g y s J =
      (g (jolt x s J)*g (mate x s J) - g (jolt y s J)*g (mate y s J)) -
      (g x*g (partner x J) - g y*g (partner y J)) := by
    unfold Decay.spinChange jolt mate
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (sqrt_nonneg _)).trans
    ((mul_add _ _ _).trans_le (add_le_add h₁ h₂))

end Raw
end Flow
end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
