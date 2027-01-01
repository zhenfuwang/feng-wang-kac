import FengWangKac.BoltzmannSharpPeakInverse

/-! # Comparison from arbitrary starting times -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Appendix.Regularized
variable {F B₀ : ℝ → ℝ}

theorem interval (hu : LogSolution b γ u t c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hp : 0 < p) (hF : ContinuousOn B₀ (Icc 0 t))
    (hd : ∀ r ∈ Icc 0 t, ∀ v, (∀ w, u r w ≤ u r v) →
      softQ b γ (u r) v ≤ G*(1+B₀ r)*(u r v)^(1+p) - (u r v)^(1+q))
    (hs : 0 ≤ s) (hst : s ≤ t) :
    height (u s)^(-p) + p/2 * (∫ r in s..t, height (u r)^(q-p)) ≤
      height (u t)^(-p) + p*G * (∫ r in s..t, 1+B₀ r) := by
  have ht : MapsTo (fun r => s+r) (Icc 0 (t-s)) (Icc 0 t) :=
    fun _ hr => Icc_subset_Icc_left hs (add_time hr)
  have ha := compare (shifted_log hu ⟨hs,hst⟩) hb hγ hp
    (B₀ := fun r => B₀ (s+r)) (hF.comp (continuous_const.add continuous_id).continuousOn ht)
    (q := q) (G := G) (fun r hr => hd _ (ht hr))
  unfold translateTime at ha
  rwa [intervalIntegral.integral_comp_add_left (fun r => height (u r)^(q-p)),
    intervalIntegral.integral_comp_add_left (fun r => 1+B₀ r),add_zero,add_sub_cancel] at ha

theorem scheme_interval (H : Law γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (S : Scheme b γ f) :
    ∃ i : ℕ, ∃ G > (0:ℝ), ∀ n s t, 0 ≤ s → s ≤ t →
      height (S.path n s)^(-(σ*k)) +
      σ*k/2 * (∫ r in s..t, height (S.path n r)^(ν₀*k-σ*k)) ≤
      height (S.path n t)^(-(σ*k)) +
      G * (∫ r in s..t, 1+PolynomialLimit.dissipation i S n r) := by
  obtain ⟨i,G,hG,hd⟩ := full H hb S
  refine ⟨i,σ*k*G,mul_pos H.p_pos hG,fun n s t hs hst => ?_⟩
  obtain ⟨_,_,_,_,hb',_⟩ := S.angular n
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t (hs.trans hst)
  exact interval hu hb'.folded (S.kinetic n) H.p_pos
    (PolynomialLimit.dissipation_continuous i S n (hs.trans hst))
    (fun r hr => hd n r hr.1) hs hst

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
