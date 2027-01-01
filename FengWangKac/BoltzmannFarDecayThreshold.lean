import FengWangKac.BoltzmannFarDecayDescent

/-! # Critical mass propagation from a single starting scale without a pressure assumption -/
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
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}

def Cascade (b : Angular) (γ κ B c₀ ε ε₀ ε₁ : ℝ) (n n₁ : ℕ) : Prop :=
  ∀ ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄ ⦃u : ℝ → Velocity → ℝ⦄
    ⦃T a : ℝ⦄, S.Limit φ u → a ∈ Ioc (0:ℝ) (1/5) →
    (∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) a B κ) →
    (∀ t ∈ Icc (0:ℝ) T, Reservoir (u t) c₀) →
    (∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε₀ n₁) →
    (∀ t ∈ Icc (0:ℝ) T, Light (u t) a κ ε₁ n₁) →
    ∀ t ∈ Icc (0:ℝ) T, ∀ r ∈ Ioc (0:ℝ) a, Light (u t) r κ ε n

theorem thresholds (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hB : 1 ≤ B) (hc : 0 < c₀)
    (hε : 0 < ε) (n : ℕ) :
    ∃ n₁ : ℕ, ∃ ε₀ > (0:ℝ), ∃ ε₁ > (0:ℝ), Cascade b γ κ B c₀ ε ε₀ ε₁ n n₁ := by
  have hν : ν₀ < 1 := by linarith only [hγ.1,hk,he]
  have hκ : κ < 3 := by linarith only [hγ.1,hb.exponent.1,he]
  have hk' : 0 < κ := by linarith
  obtain ⟨w₀,hs⟩ := tuning (show κ ∈ Ico (2:ℝ) 3 from ⟨hk,hκ⟩) hb.exponent.1 n
  obtain ⟨G,hG⟩ := charges hb hν
  obtain ⟨C,hC⟩ := slope_exists w₀.n
  obtain ⟨H,hH⟩ := tilt w₀.n
  obtain ⟨D₀,hD,hslow⟩ := gentle w₀.weight
  have hα : 6*(ν₀/6) = ν₀ := by ring
  obtain ⟨D₁,hc'⟩ := eventually_atTop.1
    (w₀.choice (CapMass.nearCost γ G) H C G B hc (half_pos hb.lower_pos) hb.exponent.1 hα)
  obtain ⟨U,hU,hu⟩ := ((eventually_ge_atTop (max (max D₀ D₁) 2)).and
    (large_cost (sub_pos.mpr hs) hε 1)).exists
  rw [one_mul,neg_sub] at hu
  simp only [max_le_iff] at hU
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := hU
  obtain ⟨n₁,hp⟩ := exists_nat_gt (entryOrder w₀)
  have hU' := hD.trans h₀
  refine ⟨n₁,U^(-w₀.s)/2,by positivity,U^(-entryOrder w₀),by positivity,?_⟩
  intro f S φ u T a hl ha hcuts hF hi hh t ht r hr
  exact exit_weight hU' hs hr.1 hu (hl.density _ ht.1)
    (descent hl hb hG hν hk he hα hc hC hH hB h₂ (hslow h₀)
      (fun y hy => hc' y (h₁.trans hy)) ha hF hcuts hp.le hi hh r hr t ht)

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
