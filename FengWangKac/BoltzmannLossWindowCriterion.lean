import FengWangKac.BoltzmannLossWindowWitness

/-! # Uniform endpoint threshold for the time distribution of high superlevel volumes -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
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
open HighTail (Weak)

/-- The neighborhood and the density cutoff multiplier may depend on the tested time. -/
def SmallDuration (u : ℝ → Velocity → ℝ) (T p₀ A c : ℝ) : Prop :=
  ∃ U ∈ Ico (0:ℝ) T, ∃ C > (0:ℝ), ∀ᶠ R : ℝ in atTop,
    R*volume.real (events u U T p₀ A C R) < c

theorem regular (ht : 0 < T) (h : LocallyBounded u T) (ha : 0 < A)
    (p₀ : ℝ) (hc : 0 < c) : SmallDuration u T p₀ A c := by
  obtain ⟨d,hd,M,_,hm⟩ := h
  let U := max 0 (T-d)
  have hu : U ∈ Ico (0:ℝ) T := ⟨le_max_left _ _,max_lt ht (sub_lt_self _ hd)⟩
  refine ⟨U,hu,1,one_pos,?_⟩
  filter_upwards [(tendsto_rpow_atTop (one_div_pos.mpr ha)).eventually
    (eventually_ge_atTop M),eventually_gt_atTop 0] with R hR hr
  have hx : events u U T p₀ A 1 R = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro s ⟨hs,L,hl,he⟩
    rw [one_mul] at hl
    have hv := hm s (by
      rw [mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith only [hs.1,show T-d ≤ U from le_max_right _ _],
        by linarith only [hs.2,hd]⟩)
    have hi : volume {v | L < u s v} = 0 := by
      have hy := hv.mono (fun _ hy => not_lt.mpr (hy.trans (hR.trans hl.le)))
      simpa only [not_not] using ae_iff.mp hy
    rw [Measure.real,hi,ENNReal.toReal_zero,mul_zero] at he
    exact (mul_nonneg (threshold_pos p₀).le (by positivity)).not_gt he
  rw [hx,measureReal_empty,mul_zero]
  exact hc

theorem criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hp : 2 ≤ p₀) (he : p₀*(3+γ) = 3) :
    ∃ c > (0:ℝ), ∀ T > (0:ℝ), SmallDuration u T p₀ (-γ-2) c ↔ LocallyBounded u T := by
  obtain ⟨Q,hq,hQ,ha⟩ := order S.soft hb.exponent.1 hc
  obtain ⟨K,hk⟩ := prices γ Q (Fisher.information f) ha
  have hc' := length_pos b ha hk.positive one_pos
  refine ⟨_,hc',fun T ht => ⟨?_,fun h => regular ht h
    (by linarith only [hc,hb.exponent.1]) p₀ hc'⟩⟩
  rintro ⟨U,hu,C,hC,hh⟩
  by_contra hs
  have hf := lower hl hb hc ht hs hq hQ ha hk hp he U hu.2 C hC
  obtain ⟨R,h₁,h₂⟩ := (hf.and_eventually hh).exists
  exact h₁.not_gt h₂

end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
