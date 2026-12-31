import FengWangKac.BoltzmannCriticalTraceProduct

/-! # A single-slice condition allowing divergence of the critical potential -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato
open LocalMass.Kato.InteriorTrace

/-- The two exponents can be chosen using the collision powers alone. -/
def Indices (κ ν₀ : ℝ) (n : ℕ) (m : ℝ) : Prop :=
  0 < n ∧ ∃ j ∈ Ioo κ 3, ∃ π₁ : CapMass.Powers κ ν₀ j,
    j ≤ π₁.η*n ∧ ∃ α, Slack π₁ α ∧ m = j/α

theorem indices (hk : κ ∈ Ico (2:ℝ) 3) (hν : ν₀ ∈ Ioo (0:ℝ) 1) :
    ∃ n m, Indices κ ν₀ n m := by
  obtain ⟨n,hn,j,hj,p,hp⟩ := admissible_exists hk hν
  obtain ⟨α,ha⟩ := slack p
  exact ⟨n,j/α,hn,j,hj,p,hp,α,ha,rfl⟩

theorem Indices.pos (hi : CriticalTrace.Indices κ ν₀ n m) (hk : 2 ≤ κ) : 0 < m := by
  obtain ⟨_,j,hj,p,_,α,ha,rfl⟩ := hi
  exact div_pos (by linarith only [hk,hj.1]) ha.pos

def Trade (f : Velocity → ℝ) (κ : ℝ) (n : ℕ) (m : ℝ) :=
  ∀ ε > (0:ℝ), ∃ a ∈ Ioc (0:ℝ) 1, ∃ B ≥ (1:ℝ),
    Budget f a κ B ∧ Light f a κ (ε/B^m) n

theorem of_trace (hh : Trace f κ n) (m : ℝ) : Trade f κ n m := by
  obtain ⟨B,_,h⟩ := hh
  intro ε he
  have hp := lt_of_lt_of_le one_pos (le_max_left (1:ℝ) B)
  obtain ⟨a,ha,hb,hl⟩ := h (ε/(max 1 B)^m) (by positivity)
  exact ⟨a,ha,max 1 B,le_max_left _ _,fun x => (hb x).trans (le_max_right _ _),hl⟩

theorem trade_gain (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hT : 0 < T)
    (hi : CriticalTrace.Indices κ ν₀ n m) (h : Trade (u T) κ n m) :
    ∃ j > κ, ∃ K, Growth (u T) 0 K j := by
  obtain ⟨hn,j,hj,p,hp,α,ha,rfl⟩ := hi
  obtain ⟨ε,hε,hg⟩ := CriticalTrace.product hl hb he hk hT hj.1 hn hp ha
  obtain ⟨a,ha,B,hB,h₁,h₂⟩ := h ε hε
  obtain ⟨s,hs,K,_,hK⟩ := hg a ha B hB h₁ h₂
  exact ⟨j,hj.1,K,hK T (right_mem_Icc.mpr hs.2.le)⟩

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
