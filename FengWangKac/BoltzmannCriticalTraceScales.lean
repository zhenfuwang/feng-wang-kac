import FengWangKac.BoltzmannCriticalTraceFamily

/-! # Sufficient smallness of one weighted cap at one radius -/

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

theorem scales (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hT : 0 < T)
    (hj : κ < j) (hn : 0 < n)
    (hn' : j ≤ π₁.η*n) (hs : Slack π₁ α) :
    ∃ r₀ ∈ Ioc (0:ℝ) 1, ∀ d ∈ Ioc (0:ℝ) r₀, ∀ a ∈ Ioc (0:ℝ) 1,
      Budget (u T) a κ (d^(-α)) → Light (u T) a κ (d^j/(2*2^n)) n →
      LeftGrowth u T j := by
  have hν : ν₀ < 1 := by linarith only [S.soft.1,hk,he]
  have hu : κ ≤ 3 := by linarith only [S.soft.1,hb.exponent.1,he]
  have hκ : 0 < κ := by linarith only [hk]
  obtain ⟨P,δ,hP,hδ,hw⟩ := family hl hb hν hk hu he hT hs.pos n
  obtain ⟨G,hG⟩ := LocalMass.charges hb hν
  obtain ⟨c₀,h₀,hF⟩ := positive_ball hl hb
  obtain ⟨c,C,hc,hC,hfr⟩ := Frozen.estimate hb hν h₀ (by norm_num : (1:ℝ) ≤ 128)
  obtain ⟨r₀,hr,hr'⟩ := CriticalTrace.threshold hs hb.exponent.1 hc hδ hC hP (nearCost γ G)
  refine ⟨r₀,hr,fun d hd a ha h₁ h₂ => ?_⟩
  have hd' : d ∈ Ioc (0:ℝ) 1 := ⟨hd.1,hd.2.trans hr.2⟩
  obtain ⟨ht,hW⟩ := hw d hd' a ha _ h₁ h₂
  have hp := hd.1
  have hδ' : 0 < δ*d^α := by positivity
  have hh := complete_interval hl hb hG hν he hκ hj hF hc hC hfr ha hn hn'
    hδ' ht hW hd' le_rfl (hr' _ hd)
  have ha' := ha.1
  have hl' : 0 ≤ T-δ*d^α*a^ν₀/2 := by linarith only [ht,hT]
  refine ⟨_,⟨hl',sub_lt_self _ (by positivity)⟩,(a^j)⁻¹,by positivity,fun t h => ?_⟩
  exact scale_growth (hl.density _ (hl'.trans h.1)) ha hκ hj (hh t h)

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
