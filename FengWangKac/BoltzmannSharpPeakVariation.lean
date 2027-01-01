import FengWangKac.BoltzmannSharpPeakControl

/-! # Total variation of the inverse peak on sliding intervals -/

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
open Peaks Smoothing
open Appendix.Regularized hiding height
variable {F B₀ : ℝ → ℝ}

theorem variation_bound (hm : MonotoneOn B₀ (Ici 0))
    (hd : ∀ s t, 0 < s → s ≤ t → F s ≤ F t + (B₀ t - B₀ s))
    (hf : ∀ r > 0, F r ∈ Icc 0 K) (hs : 0 ≤ s) (hst : s ≤ t) :
    eVariationOn F (Ioc s t) ≤ ENNReal.ofReal (K + 2*(B₀ t-B₀ s)) := by
  let V := fun r => F r + 2*B₀ r
  apply iSup_le _
  rintro ⟨n,⟨w,hw,h⟩⟩
  have ha (j : ℕ) : 0 < w j := hs.trans_lt (h j).1
  have hb (j : ℕ) : |F (w (j+1))-F (w j)| ≤ V (w (j+1))-V (w j) := by
    have hx := hw (Nat.le_succ j)
    have hy := hm (ha j).le (ha (j+1)).le hx
    unfold V
    exact abs_le.mpr ⟨by linarith only [hd _ _ (ha j) hx],by linarith only [hy]⟩
  calc
    (∑ j ∈ Finset.range n, edist (F (w (j+1))) (F (w j))) ≤
        ∑ j ∈ Finset.range n, ENNReal.ofReal (V (w (j+1))-V (w j)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [edist_dist,Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (hb j)
    _ = ENNReal.ofReal (V (w n)-V (w 0)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (abs_nonneg _).trans (hb j)),
        Finset.sum_range_sub (fun i => V (w i))]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      unfold V
      linarith only [hm hs (ha 0).le (h 0).1.le,hm (ha n).le (hs.trans hst) (h n).2,
        (hf _ (ha 0)).1,(hf _ (ha n)).2]

theorem variation (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ M > (0:ℝ), ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      eVariationOn (reciprocal (version S φ) (σ*k)) (Ioc s t) ≤ ENNReal.ofReal (M*(1+(t-s))) := by
  obtain ⟨B₀,hm,⟨K,hK,hk⟩,hd,_⟩ := control H hl hb
  obtain ⟨c,hc,hf⟩ := floor S hb
  have hp := H.p_pos
  have he : ∀ r > 0, reciprocal (version S φ) (σ*k) r ∈ Icc 0 (c^(-(σ*k))) := by
    intro r hr
    have h := inverse_limit hl hb (by linarith [H.sum,H.positive]) hr hp
    exact ⟨ge_of_tendsto' h fun n => Real.rpow_nonneg (hc.le.trans (hf (φ n) r hr.le)) _,
      le_of_tendsto' h fun n => Real.rpow_le_rpow_of_nonpos hc (hf (φ n) r hr.le)
        (neg_nonpos.mpr hp.le)⟩
  refine ⟨c^(-(σ*k))+2*K,by positivity,fun s t hs hst =>
    (variation_bound hm hd he hs hst).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  linarith only [hk s t hs hst,
    mul_nonneg (Real.rpow_nonneg hc.le (-(σ*k))) (sub_nonneg.mpr hst)]

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
