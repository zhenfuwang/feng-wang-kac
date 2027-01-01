import FengWangKac.BoltzmannBalanceTailRates

/-! # Separating the exponents of angular damping, growth and the velocity tail -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}

open HighTail (index index_mem)

/-- The exponent of the time cost when the height scale is V and
the allowed weak distribution constant has order V^G. -/
def timePower (γ P G₀ : ℝ) := exponent γ P + G₀*index γ

structure Range (γ ν₀ P G₀ : ℝ) : Prop where
  high : 3 < P
  below : 0 < exponent γ P
  growth : 0 < G₀
  room : 3 < (P-G₀)*(3+γ+ν₀)

theorem Range.positive (h : Range γ ν₀ P G₀) (hγ : VerySoft γ) : 0 < timePower γ P G₀ :=
  add_pos h.below (mul_pos h.growth (index_mem hγ).1)

/-- k₀ determines an angular interval of width M^(-k₀), ε sets the
velocity cutoff M^ε and n is the required moment order. -/
structure Orders (γ ν₀ P G₀ k₀ ε : ℝ) (n : ℕ) : Prop where
  angle : 0 < k₀
  velocity : 0 < ε
  narrow : 3*k₀ < P-G₀
  moment : P-1 < ε*n
  wins : timePower γ P G₀+3*ε < k₀*ν₀
  order : 0 < n

theorem Range.orders (h : Range γ ν₀ P G₀) (hγ : VerySoft γ) (hν : 0 < ν₀) :
    ∃ k₀ ε n, Orders γ ν₀ P G₀ k₀ ε n := by
  have ha : timePower γ P G₀/ν₀ < (P-G₀)/3 := by
    rw [div_lt_iff₀ hν]
    unfold timePower exponent index
    linarith only [h.room]
  obtain ⟨k,hk,hk'⟩ := exists_between ha
  have hk₀ := (div_pos (h.positive hγ) hν).trans hk
  have hk₁ := (div_lt_iff₀ hν).mp hk
  let ε := (k*ν₀-timePower γ P G₀)/4
  have he : 0 < ε := div_pos (sub_pos.mpr hk₁) (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt ((P-1)/ε)
  have hn' := (div_lt_iff₀' he).mp hn
  have hn₀ : 0 < (n:ℝ) :=
    (div_pos (show 0 < P-1 by linarith only [h.high]) he).trans hn
  exact ⟨k,ε,n,hk₀,he,by linarith only [hk'],hn',
    by unfold ε; linarith only [hk₁],by exact_mod_cast hn₀⟩

theorem powers (ha : a < A) (hC : 0 < C) (B : ℝ) :
    ∀ᶠ M : ℝ in atTop, B*M^a < C*M^A := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).const_mul B
  rw [mul_zero,neg_sub] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hC),eventually_gt_atTop 0] with M hm hM
  rwa [Real.rpow_sub hM,← mul_div_assoc,div_lt_iff₀ (by positivity)] at hm

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
