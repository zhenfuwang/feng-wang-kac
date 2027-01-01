import FengWangKac.BoltzmannSharpPeakSingular

/-! # Additive costs and their pointwise limits on the whole half-line -/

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

theorem split_charge (S : Scheme b γ f) (i n : ℕ) (G : ℝ)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    charge i S n G 0 s + charge i S n G s t = charge i S n G 0 t := by
  have hc : ContinuousOn (fun r => 1+PolynomialLimit.dissipation i S n r) (Icc 0 t) :=
    continuousOn_const.add (PolynomialLimit.dissipation_continuous i S n (hs.trans hst))
  unfold charge
  rw [← mul_add,intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono (Icc_subset_Icc_right hst)).intervalIntegrable_of_Icc hs)
    ((hc.mono (Icc_subset_Icc_left hs)).intervalIntegrable_of_Icc hst)]

theorem positive_charge (S : Scheme b γ f) (i n : ℕ) (hG : 0 < G)
    (hs : 0 ≤ s) (hst : s ≤ t) : 0 ≤ charge i S n G s t := by
  refine mul_nonneg hG.le (intervalIntegral.integral_nonneg hst fun r hr => ?_)
  exact add_nonneg zero_le_one (PolynomialLimit.dissipation_nonneg i S n (hs.trans hr.1))

/-- We only use pointwise compactness. The primitive need not have
an absolutely continuous limit. -/
def along : Ultrafilter ℕ := Ultrafilter.of atTop

def cumulative (i : ℕ) (S : Scheme b γ f) (φ : ℕ → ℕ) (G t : ℝ) :=
  limUnder (↑along : Filter ℕ) (fun n => charge i S (φ n) G 0 t)

theorem converge (S : Scheme b γ f) (φ : ℕ → ℕ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (i : ℕ) (hG : 0 < G) (ht : 0 ≤ t) :
    Tendsto (fun n => charge i S (φ n) G 0 t) (↑along : Filter ℕ)
      (𝓝 (cumulative i S φ G t)) := by
  obtain ⟨K,_,hk⟩ := budget S hb i hG
  let V (n : ℕ) := charge i S (φ n) G 0 t
  have hl : ∀ᶠ n in (↑along : Filter ℕ), V n ∈ Icc (0:ℝ) (K*(1+(t-0))) :=
    Eventually.of_forall fun n => ⟨positive_charge S i (φ n) hG le_rfl ht,
      hk (φ n) 0 t le_rfl ht⟩
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (along.map V) hl
  exact tendsto_nhds_limUnder (show ∃ x, Tendsto V (↑along : Filter ℕ) (𝓝 x) from ⟨x,hx⟩)

theorem increments (S : Scheme b γ f) (φ : ℕ → ℕ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (i : ℕ) (hG : 0 < G) (hs : 0 ≤ s) (hst : s ≤ t) :
    Tendsto (fun n => charge i S (φ n) G s t) (↑along : Filter ℕ)
      (𝓝 (cumulative i S φ G t - cumulative i S φ G s)) := by
  refine ((converge S φ hb i hG (hs.trans hst)).sub (converge S φ hb i hG hs)).congr'
    (Eventually.of_forall fun n => ?_)
  exact sub_eq_of_eq_add' (split_charge S i _ G hs hst).symm

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
