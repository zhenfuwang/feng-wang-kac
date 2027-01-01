import FengWangKac.BoltzmannSharpPeakThreshold

/-! # A lower bound for concentration on intervals of arbitrary length -/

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

/-- Comparison with additive cost on every interval. -/
def Comparison (i : ℕ) (S : Scheme b γ f) (p q G : ℝ) : Prop :=
  ∀ n s t, 0 ≤ s → s ≤ t →
    height (S.path n s)^(-p) + p/2*(∫ r in s..t, height (S.path n r)^(q-p)) ≤
    height (S.path n t)^(-p) + charge i S n G s t

theorem Comparison.scale (H : Comparison i S p q G) (hp : 0 < p) (hq : p < q)
    (hG : 0 < G) (n : ℕ) (hs : 0 ≤ s) (hst : s < t) :
    min 1 (p/2)*(t-s)^(p/q) ≤ height (S.path n t)^(-p) + charge i S n G s t := by
  obtain ⟨_,_,_,_,hb',_⟩ := S.angular n
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n t (hs.trans hst.le)
  have hh := (height_continuous hu hb'.folded (S.kinetic n)).mono (Icc_subset_Icc_left hs)
  have hx (r) (hr : r ∈ Icc s t) := height_pos (hu.slice r ⟨hs.trans hr.1,hr.2⟩)
  refine threshold hp hq hst hx hh ?_ ?_
  · intro r hr
    have hd := left_drop S i n G hp (hs.trans hr.1) hr.2 (H n r t (hs.trans hr.1) hr.2)
    linarith only [hd,positive_charge S i n hG hs hr.1,split_charge S i n G hs hr.1,
      split_charge S i n G (hs.trans hr.1) hr.2,split_charge S i n G hs hst.le]
  exact (le_add_of_nonneg_left (Real.rpow_nonneg
    (hx s (left_mem_Icc.mpr hst.le)).le (-p))).trans (H n s t hs hst.le)

/-- The right endpoint can be any singular time, including an accumulation
point of other singular times. No regularity inside the interval is needed. -/
theorem Comparison.spend (H : Comparison i S p q G) (hp : 0 < p) (hq : p < q)
    (hG : 0 < G) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ ≤ -2) (hs : 0 ≤ s) (hst : s < t) (ht : t ∈ singular u) :
    min 1 (p/2)*(t-s)^(p/q) ≤ cumulative i S φ G t - cumulative i S φ G s := by
  have he := ((tendsto_rpow_neg_atTop hp).comp (unbounded hl hb hc ht)).mono_left
    (show (↑along : Filter ℕ) ≤ atTop from Ultrafilter.of_le _)
  have ha := he.add (increments S φ hb i hG hs hst.le)
  rw [zero_add] at ha
  exact ge_of_tendsto' ha fun n => H.scale hp hq hG (φ n) hs hst

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
