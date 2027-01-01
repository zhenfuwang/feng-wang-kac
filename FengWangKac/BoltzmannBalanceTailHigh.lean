import FengWangKac.BoltzmannBalanceTailBand

/-! # Dominance of the angular band uniformly above the transition height -/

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

theorem Orders.beats (h : Orders γ ν₀ P G₀ k₀ ε n) (hγ : VerySoft γ)
    (hK : 0 < K) (hR : 0 < R) (hl : 0 < l) (b : Angular) :
    ∀ᶠ M : ℝ in atTop, ∀ X ∈ Icc (1:ℝ) (M^G₀),
      2*retention R (M^ε)*(4*b.betaTwo*rate γ P K X M*(2^P+1)) <
        bandCost l 1 ν₀*((M^(-k₀))⁻¹)^ν₀/2 := by
  let C := 2*(1+R)^3*(4*b.betaTwo*K*(2^P+1))
  have ht := powers h.wins (half_pos (bandCost_pos hl one_pos ν₀)) C
  filter_upwards [ht,eventually_gt_atTop 0] with M hm hM
  intro X hX
  have hβ := b.second_pos
  have hu := control_rate hγ hM hK (one_pos.trans_le hX.1).le hX.2 P
  have hv : ((M^(-k₀))⁻¹)^ν₀ = M^(k₀*ν₀) := by
    rw [Real.rpow_neg hM.le,inv_inv,← Real.rpow_mul hM.le]
  have he : (M^ε)^3 = M^(3*ε) := by
    rw [← Real.rpow_mul_natCast hM.le]
    push_cast
    rw [mul_comm ε]
  unfold retention
  rw [hv,he]
  rw [Real.rpow_add hM] at hm
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*b.betaTwo))
      (by positivity : (0:ℝ) ≤ 2^P+1)) (by positivity)) ?_
  unfold C at hm
  linarith only [hm]

theorem Orders.eventually (h : Orders γ ν₀ P G₀ k₀ ε n) (hγ : VerySoft γ)
    (hK : 0 < K) (hR : 0 < R) (hl : 0 < l) (b : Angular) (B : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ X ∈ Icc (1:ℝ) (M^G₀),
      Dominates b ν₀ l R B (rate γ P K X M) P X M n := by
  filter_upwards [h.fit,h.volume hR,h.far B,h.beats hγ hK hR hl b,eventually_ge_atTop 1]
    with M ha hv hf hh hM
  intro X hX
  have hp := one_pos.trans_le hM
  exact ⟨M^(-k₀),by positivity,M^ε,Real.one_le_rpow hM h.velocity.le,ha,
    hv X hX.2,hf X hX.1,hh X hX⟩

def Upper (b : Angular) (γ ν₀ l R B K P X V₀ : ℝ) (n : ℕ) :=
  ∀ M ≥ V₀, Dominates b ν₀ l R B (rate γ P K X M) P X M n

theorem Orders.upper (h : Orders γ ν₀ P G₀ k₀ ε n) (hg : 0 < G₀)
    (hγ : VerySoft γ) (hK : 0 < K) (hR : 0 < R) (hl : 0 < l) (b : Angular) (B : ℝ) :
    ∀ᶠ V₀ : ℝ in atTop, Upper b γ ν₀ l R B K P (V₀^G₀) V₀ n := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 (h.eventually hγ hK hR hl b B)
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop 1] with V hV hv
  exact fun M hm => ha M (hV.trans hm) (V^G₀) ⟨Real.one_le_rpow hv hg.le,
    Real.rpow_le_rpow (one_pos.trans_le hv).le hm hg.le⟩

end BalanceTail
end FengWangKac.Boltzmann.Continuation.Viscosity
