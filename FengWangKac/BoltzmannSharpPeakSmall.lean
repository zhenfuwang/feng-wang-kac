import FengWangKac.BoltzmannSharpPeakScheme
import FengWangKac.BoltzmannHSUsLimit
import FengWangKac.BoltzmannCompactChaosFloor

/-! # A single peak inequality down to the uniform Gaussian floor -/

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

theorem small_peak (hγ : VerySoft γ) (hγ₀ : VerySoft γ₀) (he : γ₀ ≤ γ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hY : 0 < Y) (ho : Dominates b b' Y)
    (hf : LogSlice f c C a A L) (hm : ∀ w, f w ≤ f v) (hv : f v ≤ 1) :
    softQ b' γ f v ≤ 2*(2+Morrey.price γ₀)*Y := by
  have hp := Morrey.price_nonneg γ₀
  have hc : loss γ f v ≤ 2+Morrey.price γ₀ := by
    linarith only [Smoothing.loss_order hγ₀ hγ he hf.density hf.continuous hm v,
      unweighted hγ₀ hf.density hf.continuous hm,mul_le_of_le_one_left hp hv]
  have ha := (mul_le_mul_of_nonneg_left hc (hf.density.pos v).le).trans
    (mul_le_of_le_one_left (by positivity) hv)
  linarith only [upper ho hb hγ hf hm,mul_le_mul_of_nonneg_right ha hY.le]

theorem full (H : Law γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D) (S : Scheme b γ f) :
    ∃ i : ℕ, ∃ G > (0:ℝ), ∀ n, ∀ t ≥ 0,
      ∀ v, (∀ w, S.path n t w ≤ S.path n t v) →
      softQ (S.law n) (exponent γ n) (S.path n t) v ≤
        G*(1+PolynomialLimit.dissipation i S n t)*(S.path n t v)^(1+σ*k) -
        (S.path n t v)^(1+ν₀*k) := by
  obtain ⟨i,G,hG,hd⟩ := scheme H hb S
  obtain ⟨c,C,hf⟩ := CompactChaos.all_floor S hb
  have hc := (hf 0 0 le_rfl).amplitude
  let Y := b.betaTwo + S.extra.betaTwo
  have hY : 0 < Y := add_pos b.second_pos S.extra.second_pos
  let K := (2*(2+Morrey.price γ)*Y+1)/c^(1+σ*k)
  have hK : 0 < K := by
    have := Morrey.price_nonneg γ
    unfold K
    positivity
  refine ⟨i,G+K,by positivity,fun n t ht v hm => ?_⟩
  have hJ := PolynomialLimit.dissipation_nonneg i S n ht
  have hv := (S.positive n ht).pos v
  rcases le_total 1 (S.path n t v) with h|h
  · exact (hd n t ht v hm h).trans (by gcongr; exact le_add_of_nonneg_right hK.le)
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice n ht
  have hj : K ≤ (G+K)*(1+PolynomialLimit.dissipation i S n t) :=
    (le_add_of_nonneg_left hG.le).trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right hJ))
  have h₀ : c ≤ S.path n t v := by simpa [bell] using ((hf n t ht).lower 0).trans (hm 0)
  rw [le_sub_iff_add_le]
  have hp := H.p_pos
  have hq := H.q_pos
  calc
    _ ≤ 2*(2+Morrey.price γ)*Y+1 := add_le_add (small_peak (S.kinetic n) H.soft
      (exponent_range S.below n).1.le hb hY (Dominates.of_scheme S n) hs hm h)
      (Real.rpow_le_one hv.le h (by positivity))
    _ = K*c^(1+σ*k) := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := by gcongr

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
