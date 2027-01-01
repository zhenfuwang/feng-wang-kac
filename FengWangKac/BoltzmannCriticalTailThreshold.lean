import FengWangKac.BoltzmannCriticalTailScale

/-! # A scale-independent smallness threshold for the joint tail -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTail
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
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}

open HighTail (index index_mem)

def active (b : Angular) (R K Q : ℝ) := 2*(1+R)^3*(4*b.betaTwo*K*(2^Q+1))

structure Choice (b : Angular) (ν₀ l R K P Q L δ : ℝ) : Prop where
  large : 1 ≤ L
  size : 256*R*2^Q ≤ L^3
  positive : 0 < δ
  narrow : 2*(L*δ^((1:ℝ)/3)) ≤ π/2
  cost : active b R K Q * δ^(1/P) < bandCost l 1 ν₀*L^(-ν₀)/2

theorem choose (b : Angular) (R K Q ν₀ : ℝ) (hl : 0 < l) (hP : 0 < P) :
    ∃ L δ, Choice b ν₀ l R K P Q L δ := by
  let L := max 1 (256*R*2^Q)
  have hL : 1 ≤ L := le_max_left _ _
  have hp := one_pos.trans_le hL
  have hc := bandCost_pos hl one_pos ν₀
  have hi : 0 < bandCost l 1 ν₀*L^(-ν₀)/2 := by positivity
  have he : Tendsto (fun δ : ℝ => active b R K Q*δ^(1/P)) (𝓝[>] 0) (𝓝 0) := by
    have ha := one_div_pos.mpr hP
    simpa only [Real.zero_rpow ha.ne',mul_zero] using
      (((Real.continuousAt_rpow_const 0 _ (Or.inr ha.le)).continuousWithinAt
        (s := Ioi (0:ℝ))).tendsto.const_mul (active b R K Q))
  have hh : Tendsto (fun δ : ℝ => 2*(L*δ^((1:ℝ)/3))) (𝓝[>] 0) (𝓝 0) := by
    have ha : (0:ℝ) < 1/3 := by norm_num
    simpa only [Real.zero_rpow ha.ne',mul_zero] using
      ((((Real.continuousAt_rpow_const 0 _ (Or.inr ha.le)).continuousWithinAt
        (s := Ioi (0:ℝ))).tendsto.const_mul L).const_mul 2)
  obtain ⟨δ,hδ,hδ',hδ''⟩ := (eventually_mem_nhdsWithin.and
    ((hh.eventually (ge_mem_nhds (half_pos pi_pos))).and (he.eventually (gt_mem_nhds hi)))).exists
  exact ⟨L,δ,hL,(le_max_right _ _).trans (le_self_pow₀ hL (by decide)),hδ,hδ',hδ''⟩

theorem Choice.fits (h : Choice b ν₀ l R K P Q L δ)
    (hP : 0 < P) (hz : 0 < z) (hd : z ≤ δ) (hM : 1 ≤ M) :
    2*radius L z M P ≤ π/2 := by
  have hp := one_pos.trans_le h.large
  have ha := Real.rpow_le_one_of_one_le_of_nonpos hM (show -P/3 ≤ 0 by linarith)
  unfold radius
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) ha)
    zero_le_two) ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hz.le hd (by norm_num : (0:ℝ) ≤ 1/3)) hp.le) zero_le_two).trans h.narrow

end CriticalTail
end FengWangKac.Boltzmann.Continuation.Viscosity
