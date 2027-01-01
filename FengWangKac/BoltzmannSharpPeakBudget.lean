import FengWangKac.BoltzmannSharpPeakIntervals

/-! # The exact integrated height exponent on sliding intervals -/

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

def charge (i : ℕ) (S : Scheme b γ f) (n : ℕ) (G s t : ℝ) :=
  G * (∫ r in s..t, 1+PolynomialLimit.dissipation i S n r)

theorem budget (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (i : ℕ) (hG : 0 < G) :
    ∃ K > (0:ℝ), ∀ n s t, 0 ≤ s → s ≤ t → charge i S n G s t ≤ K*(1+(t-s)) := by
  obtain ⟨K,hK,hk⟩ := UniformScore.intervals i S hb
  refine ⟨G*(K+1),by positivity,fun n s t hs hst => ?_⟩
  have hi := (PolynomialLimit.dissipation_continuous i S n (hs.trans hst)).mono
    (Icc_subset_Icc_left hs)
  unfold charge
  rw [intervalIntegral.integral_add intervalIntegrable_const
    (hi.intervalIntegrable_of_Icc hst),intervalIntegral.integral_const,smul_eq_mul,mul_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hk n s t hs hst]) hG.le

theorem floor (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ c > (0:ℝ), ∀ n, ∀ t ≥ 0, c ≤ height (S.path n t) := by
  obtain ⟨c,C,hf⟩ := CompactChaos.all_floor S hb
  refine ⟨c,(hf 0 0 le_rfl).amplitude,fun n t ht => ?_⟩
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  simpa [bell] using ((hf n t ht).lower 0).trans (dominates hs 0)

theorem upper_integral (H : Law γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (S : Scheme b γ f) :
    ∃ R > (0:ℝ), ∀ n s t, 0 ≤ s → s ≤ t →
      Expected (volume.restrict (Icc s t))
        (fun r => height (S.path n r)^(ν₀*k-σ*k)) (R*(1+(t-s))) := by
  obtain ⟨i,G,hG,hd⟩ := scheme_interval H hb S
  obtain ⟨K,hK,hk⟩ := budget S hb i hG
  obtain ⟨c,hc,hf⟩ := floor S hb
  have hp := H.p_pos
  refine ⟨(c^(-(σ*k))+K)/(σ*k/2),by positivity,fun n s t hs hst => ?_⟩
  obtain ⟨_,_,_,_,hb',_⟩ := S.angular n
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t (hs.trans hst)
  have hh := ((height_continuous hu hb'.folded (S.kinetic n)).rpow_const
    (p := ν₀*k-σ*k) (fun r hr => Or.inl (height_pos (hu.slice r hr)).ne')).mono
    (Icc_subset_Icc_left hs)
  refine ⟨hh.integrableOn_Icc,?_⟩
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hst,div_mul_eq_mul_div]
  apply (le_div_iff₀' (half_pos hp)).mpr
  have hl := Real.rpow_le_rpow_of_nonpos hc (hf n t (hs.trans hst)) (neg_nonpos.mpr hp.le)
  have hl' := Real.rpow_nonneg (hc.le.trans (hf n s hs)) (-(σ*k))
  have ha := hk n s t hs hst
  unfold charge at ha
  linarith only [ha,hl,hl',hd n s t hs hst,
    mul_nonneg (Real.rpow_nonneg hc.le (-(σ*k))) (sub_nonneg.mpr hst)]

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
