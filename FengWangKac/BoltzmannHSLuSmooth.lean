import FengWangKac.BoltzmannHSLuDrift

/-! # A bounded microscopic variance for smooth empirical tests -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
open Partial.Smoothing
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ W' : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Action

theorem first_difference (hd : ContDiff ℝ 2 ψ) (hK : ∀ v, ‖fderiv ℝ ψ v‖ ≤ K)
    (p : Pair) (σ : Direction) :
    |pairDelta ψ p σ| ≤ 2*K*‖shift p σ‖ := by
  have h (v w : Velocity) : |ψ v - ψ w| ≤ K*‖v-w‖ :=
    (convex_univ (𝕜 := ℝ) (E := Velocity)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd.differentiable (by norm_num) z) (fun z _ => hK z)
      (mem_univ w) (mem_univ v)
  have h₁ := h (p.1+shift p σ) p.1
  have h₂ := h (p.2-shift p σ) p.2
  rw [add_sub_cancel_left] at h₁
  rw [sub_right_comm,sub_self,zero_sub,norm_neg] at h₂
  simp only [pairDelta,pairSum,outgoing_shift]
  rw [show ψ (p.1+shift p σ) + ψ (p.2-shift p σ) - (ψ p.1 + ψ p.2) =
    ψ (p.1+shift p σ) - ψ p.1 + (ψ (p.2-shift p σ) - ψ p.2) by ring]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

def Small (ψ : Velocity → ℝ) (B : ℝ) : Prop :=
  ∀ p σ, |pairDelta ψ p σ| ≤ B * min 1 (speed p) * ‖shift p σ‖

theorem smooth_small (hd : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∃ B > (0:ℝ), Small ψ B := by
  have hm := hd.fderiv_right (m := 1) (by norm_num)
  obtain ⟨K,hK⟩ := (hc.fderiv ℝ).exists_bound_of_continuous hm.continuous
  obtain ⟨L,hL⟩ := ((hc.fderiv ℝ).fderiv ℝ).exists_bound_of_continuous
    (hm.fderiv_right (m := 0) (by norm_num)).continuous
  refine ⟨max 1 (max (2*K) (3*L)),zero_lt_one.trans_le (le_max_left _ _),fun p σ => ?_⟩
  rcases le_total 1 (speed p) with h|h
  · rw [min_eq_left h,mul_one]
    exact (first_difference hd hK p σ).trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  have hq : pairDelta ψ p σ = collisionChange ψ (p,σ) := by
    simp only [pairDelta,pairSum,collisionChange,after,before,sub_add_eq_sub_sub]
  rw [min_eq_right h,hq]
  exact (LongTime.change_bound hd hL p σ).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (speed_nonneg _)) (norm_nonneg _))

theorem cancel (hγ : VerySoft γ) (p : Pair) :
    (min 1 (speed p))^2 * radialFactor γ (speed p) ≤ 1 := by
  rcases le_total 1 (speed p) with h|h
  · rw [min_eq_left h,one_pow,one_mul]
    exact radialFactor_above hγ h
  have hs := speed_nonneg p
  rw [min_eq_right h,mul_comm,sq,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (radialFactor_times_speed hγ.1.le hs h) hs).trans
    ((one_mul _).trans_le h)

theorem square_bound (hγ : VerySoft γ) (hb : b.Folded)
    (hw : ∀ z, W₀ z ≤ full b γ z) (hψ : Small ψ B) (p : Pair) (σ : Direction)
    (hx : |x| ≤ M * |pairDelta ψ p σ|) :
    ‖W₀ (p,σ) * x^2‖ ≤ ((M * B)^2/2) * secondWeight b (dot (incoming p) σ) := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [mul_pow,sq_abs,sq_abs] at h₁
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (hψ p σ) 2
  rw [sq_abs,mul_pow,mul_pow,shift_square] at h₂
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))
  have h₄ := angularEnergy_bound hb hw p σ
  have hy := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h₄)
  have hw' := W₀.nonneg (p,σ)
  rw [Real.norm_of_nonneg (mul_nonneg hw' (sq_nonneg _))]
  refine (mul_le_mul_of_nonneg_left h₃ hw').trans ?_
  refine le_trans (b := (M*B)^2/2 * ((min 1 (speed p))^2 *
    (W₀ (p,σ) * (speed p^2 * (1-dot (incoming p) σ))))) (le_of_eq (by ring)) ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (mul_le_mul_of_nonneg_left hy (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (b.second_nonneg _ _) (cancel hγ p)

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
