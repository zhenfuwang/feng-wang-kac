import FengWangKac.BoltzmannPhysicalPeakScheme
import FengWangKac.BoltzmannPhysicalPeakBudget

/-! # An integrated comparison with no regularization cost -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak.Physical
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}
open Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
variable {Z₀ Z₁ : ℝ → ℝ} {E₀ : Set ℝ} {a₀ a₁ a₂ d₁ V₀ A₀ : ℝ}
variable {ξ : Velocity} {m₁ : ℕ}

theorem approximate_interval (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hd : ∀ n, ∀ t ≥ 0, ∀ J ≥ (1:ℝ),
      (∀ v, Expected volume (potential i (S.path n t) v (2+ν₀)) J) →
      Bound S n t (σ*k) (ν₀*k) (G*J))
    (hst : s ≤ t) (he : Icc s t ⊆ smoothTimes u) :
    ∀ᶠ n : ℕ in atTop,
      height (S.path (φ n) s)^(-(σ*k)) +
        σ*k/2*(∫ r in s..t, height (S.path (φ n) r)^(ν₀*k-σ*k)) ≤
      height (S.path (φ n) t)^(-(σ*k)) +
        σ*k*G*(∫ r in s..t, cost i ν₀ S φ u r) := by
  have hs : 0 ≤ s := (show 0 < s from (he (left_mem_Icc.mpr hst)).1).le
  have hf := (continuous H hl hb i).mono he
  have ha : MapsTo (fun r => s+r) (Icc 0 (t-s)) (Icc s t) := fun _ hr => add_time hr
  filter_upwards [transfer H hl hb he i] with n hn
  obtain ⟨_,_,_,_,hb',_⟩ := S.angular (φ n)
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular (φ n) t (hs.trans hst)
  have h₁ (r) (hr : r ∈ Icc s t) : Bound S (φ n) r (σ*k) (ν₀*k)
      (G*(1+coeff S φ i (2+ν₀) r)) :=
    hd _ _ (hs.trans hr.1) _ (le_add_of_nonneg_right (nonnegative
      (version_density hl (hs.trans hr.1)) _ _)) (hn r hr)
  have h₂ := SharpPeak.compare (shifted_log hu ⟨hs,hst⟩) hb'.folded (S.kinetic _)
    H.p_pos (B₀ := fun r => coeff S φ i (2+ν₀) (s+r))
    (hf.comp (continuous_const.add continuous_id).continuousOn ha)
    (q := ν₀*k) (G := G) (fun r hr => h₁ _ (ha hr))
  unfold translateTime at h₂
  rw [intervalIntegral.integral_comp_add_left
    (fun r => height (S.path (φ n) r)^(ν₀*k-σ*k)),
    intervalIntegral.integral_comp_add_left (fun r => 1+coeff S φ i (2+ν₀) r),
    add_zero,add_sub_cancel] at h₂
  have h₃ : (∫ r in s..t, cost i ν₀ S φ u r) =
      ∫ r in s..t, 1+coeff S φ i (2+ν₀) r := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hst]
    intro r hr
    exact indicator_of_mem (he hr) _
  rwa [h₃]

end SharpPeak.Physical
end FengWangKac.Boltzmann.Continuation.Partial
