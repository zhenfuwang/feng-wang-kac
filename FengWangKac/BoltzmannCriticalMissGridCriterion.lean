import FengWangKac.BoltzmannCriticalMissRatio

/-! # Regularity from a sampled weak distribution estimate -/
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
namespace Critical
open LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ z₂ d₃ A₁ B₀ D₃ r₁ r₂ ι₀ θ₀ : ℝ}

variable {G : Set ℝ}

def OnGrid (u : ℝ → Velocity → ℝ) (T A p q : ℝ) (G : Set ℝ) : Prop :=
  ∃ C > (0:ℝ), ∃ K > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ G → Good u T A p q C K r

theorem regular_grid (h : LocallyBounded u T) (ha : 0 < A) (p₁ q₁ : ℝ) (G : Set ℝ) :
    OnGrid u T A p₁ q₁ G := by
  obtain ⟨d,hd,M,hM,hb⟩ := h
  refine ⟨M,hM,1,one_pos,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hd,Ioc_mem_nhdsGT one_pos] with r hr hr' _ L hL
  have ht : T-r ∈ Metric.ball T d := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [hr.1,hr.2]
  have h₀ := (le_mul_of_one_le_right hM.le
    (Real.one_le_rpow ((one_le_div hr.1).mpr hr'.2) (one_div_pos.mpr ha).le)).trans_lt hL
  have hz : volume {v | L < u (T-r) v} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hb (T-r) ht] with v hv
    exact (hv.trans h₀.le).not_gt
  rw [Measure.real,hz,ENNReal.toReal_zero,mul_zero]
  have hr₀ := hr.1
  positivity

theorem grid_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (ht : 0 < T) (hg : Covers G B)
    (hp : 2 ≤ p₁) (hq : 0 ≤ q₁) (hscale : q₁*ν₀ = p₁*(3+γ+ν₀)-3)
    (hstop : q₁*index γ < 1) :
    OnGrid u T (-γ-2) p₁ q₁ G ↔ LocallyBounded u T := by
  refine ⟨?_,fun h => regular_grid h (by linarith [hb.exponent.1]) p₁ q₁ G⟩
  rintro ⟨C,hC,K,hK,hw⟩
  by_contra hs
  obtain ⟨δ,hδ,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hw
  have hB := one_pos.trans_le hg.1
  obtain ⟨s,h,⟨r,hr,h₁,h₂⟩,h₃⟩ :=
    ((bad_ratios hl hb hc ht hs hp hq hscale hstop hC hK hg.1).and_eventually
      (hg.2.and (Ioo_mem_nhdsGT (div_pos hδ hB)))).exists
  exact h r ⟨h₁,h₂⟩ (hh ⟨h₃.1.trans_le h₁,h₂.trans_lt ((lt_div_iff₀' hB).mp h₃.2)⟩ hr)

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
