import FengWangKac.BoltzmannTraceLocalPlan

/-! # Removing all velocity weights from the critical trace test -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior
namespace Single
open Partial
variable {n₂ n₃ n₄ : ℕ}

theorem Plan.level (p : Plan κ ν₀) (hw : CriticalTrace.Trade f κ 0 p.index)
    (ha : a ∈ Ioc (0:ℝ) 1) :
    ∃ ρ ∈ Ioc (0:ℝ) a, Level f κ p.μ p.w.m ρ := by
  obtain ⟨r,hr,B,hB,h₁,h₂⟩ := hw _ (Real.rpow_pos_of_pos ha.1 p.w.m)
  have hb := zero_lt_one.trans_le hB
  have hμ := p.margin.positive
  have ha' := ha.1
  have h₃ : B^(-1/p.μ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hB
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hμ.le)
  refine ⟨a*B^(-1/p.μ),⟨by positivity,mul_le_of_le_one_right ha.1.le h₃⟩,r,hr,?_,?_⟩
  · intro x
    rw [Real.mul_rpow ha.1.le (by positivity),← Real.rpow_mul hb.le,
      show (-1/p.μ)* -p.μ = 1 by field_simp,Real.rpow_one]
    exact (h₁ x).trans (le_mul_of_one_le_left hb.le ((Real.rpow_zero a).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_ge ha.1 ha.2 (neg_nonpos.mpr hμ.le))))
  intro y
  rw [Real.mul_rpow ha.1.le (by positivity),← Real.rpow_mul hb.le,
    show (-1/p.μ)*p.w.m = -p.index by unfold Plan.index; ring,Real.rpow_neg hb.le,
    ← div_eq_mul_inv]
  simpa only [pow_zero,one_mul] using h₂ y

theorem Plan.upgrade (p : Plan κ ν₀)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (ht : 0 < T)
    (hw : CriticalTrace.Trade (u T) κ 0 p.index) :
    CriticalTrace.Trade (u T) κ p.n p.m := by
  intro ε hε
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((eventually_mem_set.mpr (Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))).and
      (lift hl hb hk he ht p.margin p.positive p.slack hε))
  change 0 < a at ha
  obtain ⟨ρ,hρ,h⟩ := p.level hw (show min a 1 ∈ Ioc (0:ℝ) 1 from
    ⟨lt_min ha one_pos,min_le_right _ _⟩)
  have h₁ := ha' (show ρ ∈ Ioc (0:ℝ) a from ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩)
  obtain ⟨r,hr,hb',hh⟩ := h₁.2 h
  exact ⟨r,hr,ρ^(-p.μ),(Real.rpow_zero ρ).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_ge hρ.1 h₁.1.2
      (neg_nonpos.mpr p.margin.positive.le)),hb',hh⟩

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
