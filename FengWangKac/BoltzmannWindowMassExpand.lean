import FengWangKac.BoltzmannWindowMassForward

/-! # Allowing any positive duration coefficient by changing the mass threshold -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace WindowMass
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
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}

theorem Test.expand (h : Test u T κ ν₀ j (δ/L^κ) H)
    (hf : ∀ t ≥ (0:ℝ), Density (u t)) (ht : 0 < T)
    (hn : 0 < ν₀) (hL : 1 ≤ L) (hc : K ≤ H*L^ν₀) :
    Test u T κ ν₀ j δ K := by
  obtain ⟨r,hr,h⟩ := h
  have hp := one_pos.trans_le hL
  obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (LocalMass.small_cost hn ht K)
  refine ⟨min a (r/L),lt_min ha (div_pos hr hp),?_⟩
  intro d hd t hs v
  have hw := hd.1
  have hm : d ≤ L*d := le_mul_of_one_le_left hw.le hL
  have hr' : L*d ≤ r := (le_div_iff₀' hp).mp (hd.2.trans (min_le_right _ _))
  have ht' := (sub_nonneg.mpr (hh (show d ∈ Ioc (0:ℝ) a from
    ⟨hw,hd.2.trans (min_le_left _ _)⟩))).trans hs.1.le
  have hs' : T-H*(L*d)^ν₀ < t := by
    rw [Real.mul_rpow hp.le hw.le,← mul_assoc]
    exact lt_of_le_of_lt (sub_le_sub_left (mul_le_mul_of_nonneg_right hc (by positivity)) _) hs.1
  have hd' := h (L*d) ⟨by positivity,hr'⟩ t ⟨hs',hs.2⟩ v
  have hv := bracket_pos v
  refine le_trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set (hf t ht').integrable.integrableOn
      (ae_of_all _ (hf t ht').nonneg) (ae_of_all _ fun _ h => closedBall_subset_closedBall hm h))
      (by positivity : 0 ≤ (bracket v ^ j)^3)) (hd'.trans_eq ?_)
  rw [Real.mul_rpow hp.le hw.le,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem shortened (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hH : 0 < H) :
    ∃ δ > (0:ℝ), ∀ T > (0:ℝ),
      Test u T (-γ-ν₀) ν₀ (3/ν₀) δ H → LocallyBounded u T := by
  obtain ⟨K,hK,δ,hδ,h⟩ := forward hl hb hc
  have hn := hb.exponent.1
  obtain ⟨L,hL,he⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_atTop hn).eventually (eventually_ge_atTop (K/H)))).exists
  have hp := one_pos.trans_le hL
  refine ⟨δ/L^(-γ-ν₀),by positivity,fun T ht hs => ?_⟩
  exact h T ht (hs.expand hl.density ht hn hL ((div_le_iff₀' hH).mp he))

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity
