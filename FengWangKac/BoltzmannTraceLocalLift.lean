import FengWangKac.BoltzmannTraceLocalWeight

/-! # Upgrading a uniform unweighted cap estimate on one slice -/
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

variable {w₀ : Indices γ₁ ν₀}

def Level (f : Velocity → ℝ) (κ μ F ρ : ℝ) :=
  ∃ r ∈ Ioc (0:ℝ) 1, Budget f r κ (ρ^(-μ)) ∧
    ∀ y, sample (CapMass.cap r) f y ≤ ρ^F*r^κ

theorem lift (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (ht : 0 < T) (h : Margin w₀ κ μ θ)
    (hm : 0 < m) (hc : θ*n + μ*m < w₀.m) (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Level (u T) κ μ w₀.m ρ →
      ∃ r ∈ Ioc (0:ℝ) 1, Budget (u T) r κ (ρ^(-μ)) ∧
        Light (u T) r κ (ε/(ρ^(-μ))^m) n := by
  obtain ⟨a,ha,h'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    ((region hl hb hk he ht h).and (weight_cost hc hε))
  filter_upwards [Ioc_mem_nhdsGT (mem_Ioi.mp ha)] with ρ hr
  rintro ⟨r,hr',hB,hcap⟩
  refine ⟨r,hr',hB,?_⟩
  intro y
  have hw (z : ℝ) := weight_at (z₀ := z) (κ := κ) (F := w₀.m) (n := n) (y := y)
    (θ := θ) (ρ := ρ) h.positive hm hε hr'.1 (hl.density _ ht.le)
  rcases le_total (bracket y) (ρ^(-θ)) with hy|hy
  · exact hw ρ ⟨hr.1,le_rfl⟩ hy (h' hr).2 (hcap y)
  obtain ⟨z,hz,hy'⟩ := reparametrize h.growth hr.1 hy
  have h₁ := h' (show z ∈ Ioc (0:ℝ) a from ⟨hz.1,hz.2.trans hr.2⟩)
  have h₂ := Real.rpow_le_rpow_of_nonpos hz.1 hz.2 (neg_nonpos.mpr h.positive.le)
  exact hw z hz hy'.le h₁.2 (h₁.1.boundary y hy' r hr' (fun x => (hB x).trans h₂))

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
