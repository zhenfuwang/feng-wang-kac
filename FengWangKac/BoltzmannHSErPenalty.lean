import FengWangKac.BoltzmannHSErRadius

/-! # Coercivity of the leading differentiated collision -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

open Appendix.Regularized Decay
variable {c₀ A₀ Λ : ℝ}
open Viscosity Appendix.ClassicalUpgrade
open Appendix.ClassicalUpgrade.HigherOrder
namespace Smoothing

variable {ν₁ μ α₀ Λ₀ W H : ℝ} {β₁ : ℝ → ℝ}
variable {ξ ξ' y₀ y₁ y₂ : Velocity} {J : Spin}
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {xs ys zs : List Velocity} {i j' n' : ℕ}
theorem penalty_point (hγ : VerySoft γ) (hs : FoldAngle s)
    (hm : ∀ w, g w ≤ g v) (hn : ∀ w, 0 ≤ f w) (hv : g v = m)
    (hp : 0 ≤ m) (d : ℝ) (J : Spin) :
    angularProduct γ s g f v J + penalty f g v s J ≤
      4*m*tariff d s * (spinWeight J*f (partner v J)) := by
  have hg := hs.gain_ge hγ
  have hd := ((le_abs_self _).trans (hs.gain_defect hγ)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.sin_nonneg (sin_le hs.1.le) 2) zero_le_two)
  have h₀ : Third.mirror γ s J g v + (g v - g (v+recoil s J)) ≤ 4*m*s^2 := by
    unfold Third.mirror
    subst m
    linarith only [mul_le_mul_of_nonneg_left (hm (v+recoil s J)) (sub_nonneg.mpr hg),
      mul_le_mul_of_nonneg_left (hm (v+ -recoil s J)) (zero_le_one.trans hg),
      mul_le_mul_of_nonneg_right hd hp]
  change Third.mirror γ s J g v * f (partner v J) +
    (g v - g (v+recoil s J)) * f (partner v J) ≤ _
  rw [← add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hn _)
  exact h₀.trans ((mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Real.rpow_nonneg hs.1.le (1-d))) (by positivity)).trans
      (le_mul_of_one_le_right (mul_nonneg (by positivity) (tariff_nonneg d hs))
        (spinWeight_one _)))

theorem penalty_angle (hf : Background f K) (ht : TwoGaussians f c C a A)
    (hf' : Second 8 f L) (hg' : Second 8 (inc ξ g) M)
    (hg : Continuous g) (hu : ∀ w, |g w| ≤ R*Z^d)
    (hm : ∀ w, inc ξ g w ≤ inc ξ g v)
    (he : inc ξ g v = height d Z h) (hx : ‖ξ‖ ≤ h)
    (hd : Margin d) (hh : h ∈ Ioc (0:ℝ) 1) (hz : 1 ≤ Z) (hr : startCost R ≤ Z^d)
    (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (hl : γ₀ ≤ γ) (hs : FoldAngle s) :
    pairAngle γ (inc ξ g) f v s +
      (band (width d Z h)).indicator
        (fun _ => floorCost c A * height d Z h / (sweep*HigherOrder.radius v^4)) s ≤
      4*height d Z h*tariff d s * spinBudget γ₀ K 1 := by
  have hp := height_pos (zero_lt_one.trans_le hz) hh.1 d
  have hw : 0 < sweep*HigherOrder.radius v^4 := mul_pos sweep_pos (pow_pos (HigherOrder.radius_pos _) _)
  have hi := spin_base hγ hγ₀ hl hf.continuous.measurable hf.nonneg hf.bound hf.expected v
  have hj := hi.scale (mul_nonneg (by positivity : 0 ≤ 4*height d Z h) (tariff_nonneg d hs))
  have ho := pair_angle hg' hf' hγ v hs
  have h₀ := penalty_int hf (inc_cont hg ξ) (Third.uniform_value hg') hγ v s
  have h₁ := (integral_mono (ho.1.add'' h₀) hj.integrable
    (penalty_point hγ hs hm hf.nonneg he hp.le d)).trans hj.le
  rw [integral_add ho.1 h₀] at h₁
  rw [ho.2]
  refine le_trans (add_le_add le_rfl ?_) h₁
  by_cases ha : s ∈ band (width d Z h)
  · rw [indicator_of_mem ha,div_le_iff₀ hw,mul_comm _ (sweep*HigherOrder.radius v^4)]
    obtain ⟨_,h₂,h₃⟩ := comparison_width hd hh hz hr hu he
    refine le_trans ?_ (penalty_lower hf ht hg hu hm hx hh.1 hγ hs h₂ ha.1.le)
    rw [floorCost,mul_assoc,he]
    exact mul_le_mul_of_nonneg_left (by linarith only [h₃]) (compactFloor_pos ht.lower_pos _).le
  rw [indicator_of_notMem ha]
  exact integral_nonneg (penalty_nonneg hf.nonneg hm s)


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
