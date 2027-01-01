import FengWangKac.BoltzmannTraceLocalLift

/-! # One-slice exponents depending only on the two collision powers -/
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

structure Plan (κ ν₀ : ℝ) where
  n : ℕ
  m : ℝ
  γ₁ : ℝ
  w : Indices γ₁ ν₀
  μ : ℝ
  exponents : CriticalTrace.Indices κ ν₀ n m
  positive : 0 < m
  margin : Margin w κ μ μ
  slack : μ*n+μ*m < w.m

theorem plan (hk : κ ∈ Ico (2:ℝ) 3) (hν : ν₀ ∈ Ioo (0:ℝ) 1) :
    Nonempty (Plan κ ν₀) := by
  obtain ⟨n,m,hi⟩ := CriticalTrace.indices hk hν
  have hm := hi.pos hk.1
  obtain ⟨γ₁,hγ,hγ'⟩ := exists_between hk.2
  obtain ⟨w⟩ := indices (show γ₁ ∈ Ico (2:ℝ) 3 from ⟨hk.1.trans hγ.le,hγ'⟩) hν.1
  have h₁ := sub_pos.mpr hγ
  have h₂ := sub_pos.mpr (mul_lt_of_lt_one_left hν.1 w.band.2)
  have h₃ := sub_pos.mpr w.band.2
  have h₄ := div_pos w.scale (show 0 < (n:ℝ)+m by positivity)
  obtain ⟨μ,hμ,h⟩ := exists_between
    (show 0 < min ((γ₁-κ)/5) (min ((ν₀-w.k*ν₀)/4) (min (1-w.k) (w.m/(n+m)))) from
      lt_min (by positivity) (lt_min (by positivity) (lt_min h₃ h₄)))
  simp only [lt_min_iff] at h
  rcases h with ⟨ha,hb,hc,hd⟩
  exact ⟨n,m,γ₁,w,μ,hi,hm,⟨hμ,hμ,by linarith,by linarith,by linarith⟩,
    by linarith only [(lt_div_iff₀ (by positivity : 0 < (n:ℝ)+m)).mp hd]⟩

def Plan.index (p : Plan κ ν₀) := p.w.m/p.μ

theorem Plan.index_pos (p : Plan κ ν₀) : 0 < p.index :=
  div_pos p.w.scale p.margin.positive

end Single
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
