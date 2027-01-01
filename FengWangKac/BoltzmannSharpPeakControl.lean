import FengWangKac.BoltzmannSharpPeakScaleCost

/-! # One increasing function accounts for every singular interval and every decrease -/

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

theorem cumulative_control (S : Scheme b γ f) (φ : ℕ → ℕ)
    (hb : PowerAngles b β ν₀ (π/2) l D) (i : ℕ) (hG : 0 < G) :
    MonotoneOn (cumulative i S φ G) (Ici 0) ∧
    ∃ K > (0:ℝ), ∀ s t, 0 ≤ s → s ≤ t →
      cumulative i S φ G t - cumulative i S φ G s ≤ K*(1+(t-s)) := by
  obtain ⟨K,hK,hk⟩ := budget S hb i hG
  refine ⟨fun s hs t _ hst => sub_nonneg.mp (ge_of_tendsto'
    (increments S φ hb i hG hs hst) fun n => positive_charge S i (φ n) hG hs hst),
    K,hK,fun s t hs hst => le_of_tendsto' (increments S φ hb i hG hs hst)
      fun n => hk (φ n) s t hs hst⟩

/-- The negative power of the peak uses the value zero at unbounded slices. -/
def reciprocal (u : ℝ → Velocity → ℝ) (p t : ℝ) := height (u t)^(-p)

theorem control (H : Law γ ν₀ σ k) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ B₀ : ℝ → ℝ, MonotoneOn B₀ (Ici 0) ∧
      (∃ K > (0:ℝ), ∀ s t, 0 ≤ s → s ≤ t → B₀ t - B₀ s ≤ K*(1+(t-s))) ∧
      (∀ s t, 0 < s → s ≤ t → reciprocal (version S φ) (σ*k) s ≤
        reciprocal (version S φ) (σ*k) t + (B₀ t - B₀ s)) ∧
      (σ < ν₀ → ∀ s t, 0 ≤ s → s < t → t ∈ singular u →
        min 1 (σ*k/2)*(t-s)^(σ/ν₀) ≤ B₀ t - B₀ s) := by
  have hc : γ+ν₀ ≤ -2 := by linarith [H.sum,H.positive]
  obtain ⟨i,G,hG,hd⟩ := scheme_interval H hb S
  change Comparison i S (σ*k) (ν₀*k) G at hd
  obtain ⟨ha,hh⟩ := cumulative_control S φ hb i hG
  refine ⟨cumulative i S φ G,ha,hh,?_,?_⟩
  · intro s t hs hst
    have hU : (↑along : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    exact le_of_tendsto_of_tendsto' ((inverse_limit hl hb hc hs H.p_pos).mono_left hU)
      (((inverse_limit hl hb hc (hs.trans_le hst) H.p_pos).mono_left hU).add
        (increments S φ hb i hG hs.le hst))
      fun n => left_drop S i (φ n) G H.p_pos hs.le hst (hd (φ n) s t hs.le hst)
  intro hq s t hs hst ht
  have he := hd.spend H.p_pos (mul_lt_mul_of_pos_right hq H.exponent) hG hl hb hc hs hst ht
  rwa [mul_div_mul_right _ _ H.exponent.ne'] at he

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
