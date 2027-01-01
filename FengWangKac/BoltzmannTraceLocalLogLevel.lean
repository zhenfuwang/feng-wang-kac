import FengWangKac.BoltzmannTraceLocalLogStep
import FengWangKac.BoltzmannFocusCriterion

/-! # A pressure bound polynomial in inverse scale implies a small unweighted cap -/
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

variable (p₀ : Plan κ ν₀)

theorem log_level (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (ht : 0 < T) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ r ∈ Ioc (0:ℝ) (1/4), ρ^(-depth p₀) ≤ -Real.log r →
      Budget (u T) r κ (ρ^(-p₀.μ)) → Level (u T) κ p₀.μ p₀.w.m ρ := by
  have hu : κ ≤ 3 := by linarith [S.soft.1,hb.exponent.1]
  have hm := p₀.margin.positive
  obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (region hl hb hk he ht p₀.margin)
  filter_upwards [Ioc_mem_nhdsGT (mem_Ioi.mp ha),cost p₀,
    Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)] with ρ hr hc hρ
  intro r hr' hlog hB
  have hf := hl.density T ht.le
  have h₄ : 4*r ∈ Ioc (0:ℝ) 1 := ⟨by linarith [hr'.1],by linarith [hr'.2]⟩
  have h₁ := increase hf (by linarith) hr'.1 (show r ≤ 4*r by linarith [hr'.1]) hB
  refine ⟨4*r,h₄,h₁,?_⟩
  intro y
  rcases le_total (bracket y) (ρ^(-p₀.μ)) with hy|hy
  · exact interior p₀ hf hk hu hρ hr'.1 (ha' hr) (hc.trans hlog) hB hy
  obtain ⟨z,hz,hy'⟩ := reparametrize hm hr.1 hy
  have h₂ := ha' (show z ∈ Ioc (0:ℝ) a from ⟨hz.1,hz.2.trans hr.2⟩)
  have h₃ := Real.rpow_le_rpow_of_nonpos hz.1 hz.2 (neg_nonpos.mpr hm.le)
  exact (h₂.boundary y hy' _ h₄ (fun x => (h₁ x).trans h₃)).trans
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hz.1.le hz.2 p₀.w.scale.le)
      (Real.rpow_nonneg h₄.1.le _))

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
