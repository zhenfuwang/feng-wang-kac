import FengWangKac.BoltzmannHSEvThreshold

/-! # Differentiating the weighted contact in time -/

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
variable {g₁ g₂ : Velocity → ℝ} {i' k₀ k₁ n₀ n₁ : ℕ}
variable {k₂ k₃ : ℕ}
variable {I : Set ℝ} {t t₀ : ℝ} {u' : ℝ → Velocity → ℝ}
theorem dirs_evolves (hu : Stable I u) (hd : Stable I u') (he : Evolves I u u')
    (hi : Convex ℝ I) (hw : Fits xs 1) :
    Evolves I (fun t => directions xs (u t)) (fun t => directions xs (u' t)) := by
  induction xs generalizing u u' with
  | nil => exact he
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := fits_cons.mp hw
    exact ih (hu.spatial hx) (hd.spatial hx) (he.spatial hi hu hd hx) hxs

theorem max_slope {F : ℝ → ℝ} (ht : t ∈ Ioc a T)
    (hd : HasDerivWithinAt F L (Icc a T) t)
    (hm : ∀ r ∈ Icc a T, F r ≤ F t) : 0 ≤ L := by
  have hs : Ico a t ⊆ Icc a T := fun _ h => ⟨h.1,h.2.le.trans ht.2⟩
  have hh := (hasDerivWithinAt_iff_tendsto_slope' (show t ∉ Ico a t by simp)).mp (hd.mono hs)
  rw [nhdsWithin_Ico_eq_nhdsLT ht.1] at hh
  apply ge_of_tendsto hh
  filter_upwards [Ico_mem_nhdsLT ht.1] with r hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm r (hs hr))) (sub_nonpos.mpr hr.2.le)

theorem weighted_max (hu : Stable (Icc a T) u) (hu' : Stable (Icc a T) u')
    (he : Evolves (Icc a T) u u') (ht : t ∈ Ioc a T)
    (hw : Fits xs 1) (hh : 0 < h)
    (hm : ∀ r ∈ Icc a T, score u a d xs r v h ξ ≤ score u a d xs t v h ξ) :
    0 ≤ d⁻¹*inc ξ (directions xs (u t)) v + (t-a)*inc ξ (directions xs (u' t)) v := by
  have hi := dirs_evolves hu hu' he (convex_Icc _ _) hw t (Ioc_subset_Icc_self ht)
  have h₁ : HasDerivWithinAt (fun r => inc ξ (directions xs (u r)) v)
      (inc ξ (directions xs (u' t)) v) (Icc a T) t := (hi (v+ξ)).sub (hi v)
  have hp := sub_pos.mpr ht.1
  have h₂ := (((hasDerivAt_id' t).hasDerivWithinAt (s := Icc a T)).sub_const a).rpow_const
    (p := d⁻¹) (Or.inl hp.ne')
  have h₃ := max_slope ht (h₂.mul h₁) (fun r hr =>
    (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hh (1-d))).mp (hm r hr))
  have h₄ : (t-a)^d⁻¹ = (t-a)^(d⁻¹-1)*(t-a) := by
    rw [Real.rpow_sub hp,Real.rpow_one,div_mul_cancel₀ _ hp.ne']
  rw [one_mul,h₄] at h₃
  apply nonneg_of_mul_nonneg_right _ (Real.rpow_pos_of_pos hp (d⁻¹-1))
  linarith only [h₃]


end Smoothing

end FengWangKac.Boltzmann.Continuation.Partial
