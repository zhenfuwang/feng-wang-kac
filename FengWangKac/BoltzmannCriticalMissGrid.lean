import FengWangKac.BoltzmannCriticalMissWideDetect
import FengWangKac.BoltzmannCriticalMissGain

/-! # Terminal time grids with bounded ratios between successive lags -/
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

/-- Every sufficiently small multiplicative interval of fixed ratio B
contains a sampled lag. The set may be countable. -/
def Covers (G : Set ℝ) (B : ℝ) : Prop :=
  1 ≤ B ∧ ∀ᶠ x in 𝓝[>] (0:ℝ), ∃ r ∈ G, x ≤ r ∧ r ≤ B*x

theorem geometric (ha : 0 < a) (hh : ρ ∈ Ioo (0:ℝ) 1) :
    Covers (range fun i : ℕ => a*ρ^i) (1/ρ) := by
  refine ⟨(one_le_div hh.1).mpr hh.2.le,?_⟩
  filter_upwards [Ioc_mem_nhdsGT ha] with s hs
  obtain ⟨i,h₁,h₂⟩ := exists_nat_pow_near_of_lt_one (div_pos hs.1 ha)
    ((div_le_one ha).mpr hs.2) hh.1 hh.2
  refine ⟨a*ρ^i,⟨i,rfl⟩,(div_le_iff₀' ha).mp h₂,?_⟩
  rw [pow_succ,lt_div_iff₀' ha,← mul_assoc] at h₁
  rw [one_div,← div_eq_inv_mul]
  exact (le_div_iff₀ hh.1).mpr h₁.le

theorem Covers.sample (hg : Covers G B) (hH : 0 < H) (hδ : 0 < δ) :
    ∀ᶠ R : ℝ in atTop, ∃ r ∈ G, r ∈ Ioo (0:ℝ) δ ∧ H/R ≤ r ∧ r ≤ B*H/R := by
  have ht : Tendsto (fun R : ℝ => H/R) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop 0).mono fun _ h => div_pos hH h⟩
  have ht' : Tendsto (fun R : ℝ => B*H/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [ht.eventually hg.2,ht'.eventually (gt_mem_nhds hδ),eventually_gt_atTop 0]
    with R h hδ' hR
  obtain ⟨r,hr,h₁,h₂⟩ := h
  rw [← mul_div_assoc] at h₂
  exact ⟨r,hr,⟨(div_pos hH hR).trans_le h₁,h₂.trans_lt hδ'⟩,h₁,h₂⟩

theorem Lasts.sampled (h : Lasts u T M Y R c H) (hr : H/R ≤ r) (hr' : r ≤ c/R) :
    0 ≤ T-r ∧ Y/2 < tail (M/2) (u (T-r)) := by
  obtain ⟨t,ht,hn,hh⟩ := h
  have hs : T-r ∈ Icc (t-c/R) t := by
    constructor <;> linarith only [hr,hr',ht.1,ht.2]
  exact ⟨hn.trans hs.1,hh _ hs⟩

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity
