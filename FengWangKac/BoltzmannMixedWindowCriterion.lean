import FengWangKac.BoltzmannMixedWindowCharge

/-! # An endpoint duration test with the exact velocity weight -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MixedWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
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
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open LossWindow CriticalWindow
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ : ℝ}

def Test (u : ℝ → Velocity → ℝ) (T p₁ q₁ w₀ A K c : ℝ) : Prop :=
  ∃ U ∈ Ico (0:ℝ) T, ∃ C > (0:ℝ), ∀ᶠ B : ℝ in atTop,
    B*volume.real (events u U T p₁ q₁ w₀ A C K B) ≤ c

theorem of_local (ht : 0 < T) (h : LocallyBounded u T) (ha : 0 < A)
    (p₁ q₁ w₀ : ℝ) (hk : 0 < K) (hc : 0 < c) : Test u T p₁ q₁ w₀ A K c := by
  obtain ⟨d,hd,M,_,hm⟩ := h
  let U := max 0 (T-d)
  have hu : U ∈ Ico (0:ℝ) T := ⟨le_max_left _ _,max_lt ht (sub_lt_self _ hd)⟩
  refine ⟨U,hu,1,one_pos,?_⟩
  filter_upwards [(tendsto_rpow_atTop (one_div_pos.mpr ha)).eventually
    (eventually_ge_atTop M),eventually_gt_atTop 0] with R hR hr
  have hx : events u U T p₁ q₁ w₀ A 1 K R = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro s ⟨hs,L,hl,V,_,he⟩
    rw [one_mul] at hl
    have hv := hm s (by
      rw [mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith only [hs.1,show T-d ≤ U from le_max_right _ _],
        by linarith only [hs.2,hd]⟩)
    have hi : volume (region L V (u s)) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hv)
      intro v h hh
      exact h.2.not_ge (hh.trans (hR.trans hl.le))
    rw [Measure.real,hi,ENNReal.toReal_zero,mul_zero,zero_mul] at he
    exact (mul_nonneg hk.le (by positivity)).not_gt he
  rw [hx,measureReal_empty,mul_zero]
  exact hc.le

theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hp : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ ≤ 1) :
    ∃ K > (0:ℝ), ∃ c > (0:ℝ), ∀ T > (0:ℝ),
      Test u T p₁ q₁ (weight γ P q₁) (-γ-2) K c ↔ LocallyBounded u T := by
  obtain ⟨Q,hq,hQ,ha⟩ := LossWindow.order S.soft hb.exponent.1 hc
  obtain ⟨K,hk⟩ := prices γ Q (Fisher.information f) ha
  obtain ⟨R,_,hr⟩ := ready hl
  obtain ⟨L,δ,h⟩ := CriticalTail.choose b R (8*K) Q ν₀ hb.lower_pos hP
  obtain ⟨hη,ht'⟩ := factors b ha hk.positive
  have h₁ := amount_pos γ q₁ h.positive hη
  refine ⟨_,h₁,_,ht',fun T ht => ⟨?_,fun hh => of_local ht hh
    (by linarith only [hc,hb.exponent.1]) _ _ _ h₁ ht'⟩⟩
  rintro ⟨U,hu,C,hC,hh⟩
  by_contra hs
  have hf := lower hl hb hc ht hs hr hq hQ ha hk h hP he hp hscale hstop hu hC
  obtain ⟨B,h₂,h₃⟩ := (hf.and_eventually hh).exists
  exact h₂.not_ge h₃

end MixedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
