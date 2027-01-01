import FengWangKac.BoltzmannMixedWindowTail

/-! # An endpoint smallness criterion using a single weighted weak norm -/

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

def WeakDuration (u : ℝ → Velocity → ℝ) (T p₁ q₁ w₀ A K c : ℝ) : Prop :=
  ∃ U ∈ Ico (0:ℝ) T, ∃ C > (0:ℝ), ∀ᶠ B : ℝ in atTop,
    B*volume.real (large u U T p₁ q₁ w₀ A C K B) ≤ c

theorem WeakDuration.joint (hl : S.Limit φ u) (hp : 0 < p₁) (hw : 0 ≤ w₀)
    (h : WeakDuration u T p₁ q₁ w₀ A K c) : Test u T p₁ q₁ w₀ A K c := by
  obtain ⟨U,hu,C,hC,hh⟩ := h
  refine ⟨U,hu,C,hC,?_⟩
  filter_upwards [hh,eventually_gt_atTop 0] with B h' hB
  exact le_trans (mul_le_mul_of_nonneg_left
    (measureReal_mono (enlargement hl hu.1 hC hB hp hw _ _ _ _)
      (measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne)) hB.le) h'

theorem regular (hl : S.Limit φ u) (ht : 0 < T) (h : LocallyBounded u T) (ha : 0 < A)
    (hp : 0 < p₁) (hq : 0 ≤ q₁) (w₀ : ℝ) (hk : 0 < K) (hc : 0 < c) :
    WeakDuration u T p₁ q₁ w₀ A K c := by
  obtain ⟨d,hd,L,hL,hm⟩ := h
  let U := max 0 (T-d)
  have hu : U ∈ Ico (0:ℝ) T := ⟨le_max_left _ _,max_lt ht (sub_lt_self _ hd)⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (w₀/p₁*(p₁+1)))
  obtain ⟨hn',hn''⟩ := max_lt_iff.mp hn
  obtain ⟨Z,hZ,hh⟩ := hl.moment n (by exact_mod_cast hn')
  refine ⟨U,hu,1,one_pos,?_⟩
  filter_upwards [(tendsto_rpow_atTop (one_div_pos.mpr ha)).eventually
    (eventually_ge_atTop (L^p₁*Z/K)),eventually_ge_atTop 1] with B h₁ hB
  have h₀ := one_pos.trans_le hB
  have hx : large u U T p₁ q₁ w₀ A 1 K B = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro s ⟨hs,M,hM,he⟩
    rw [one_mul] at hM
    have hv := hm s (by
      rw [mem_ball,Real.dist_eq,abs_lt]
      exact ⟨by linarith only [hs.1,show T-d ≤ U from le_max_right _ _],
        by linarith only [hs.2,hd]⟩)
    have h₂ := hu.1.trans hs.1.le
    have h₃ := lt_trans (by positivity : 0 < B^(1/A)) hM
    have h₄ := tail_price (hl.density _ h₂) hv hL h₃ hp hn''.le (hh s h₂)
    apply he.not_ge
    refine h₄.trans (le_trans ?_ (le_mul_of_one_le_right hk.le (Real.one_le_rpow hB hq)))
    rw [div_le_iff₀ h₃,mul_comm K M]
    exact (div_le_iff₀ hk).mp (h₁.trans hM.le)
  rw [hx,measureReal_empty,mul_zero]
  exact hc.le

theorem weak_criterion (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2)
    (hP : 0 < P) (he : P*(3+γ+ν₀) = 3)
    (hq : 0 ≤ q₁) (hp : 2 ≤ p₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3) (hstop : q₁*index γ ≤ 1) :
    ∃ K > (0:ℝ), ∃ c > (0:ℝ), ∀ T > (0:ℝ),
      WeakDuration u T p₁ q₁ (weight γ P q₁) (-γ-2) K c ↔ LocallyBounded u T := by
  obtain ⟨K,hK,c,hc',hh⟩ := criterion hl hb hc hP he hp hscale hstop
  have hp' : 0 < p₁ := by linarith
  exact ⟨K,hK,c,hc',fun T ht => ⟨fun h => (hh T ht).mp
    (h.joint hl hp' (weight_nonnegative hP hstop)),fun h =>
      regular hl ht h (by linarith only [hc,hb.exponent.1]) hp' hq _ hK hc'⟩⟩

end MixedWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
