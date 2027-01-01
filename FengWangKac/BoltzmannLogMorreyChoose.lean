import FengWangKac.BoltzmannLogMorreyCascade

/-! # One starting radius and a critical weighted bound at time zero suffice -/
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
namespace LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}

open CriticalBand

def Carries (b : Angular) (γ κ B c₀ ε ε₀ ε₁ : ℝ) (n n₁ : ℕ) : Prop :=
  ∀ ⦃f : Velocity → ℝ⦄ ⦃S : Scheme b γ f⦄ ⦃φ : ℕ → ℕ⦄ ⦃u : ℝ → Velocity → ℝ⦄
    ⦃T a : ℝ⦄, S.Limit φ u → a ∈ Ioc (0:ℝ) (1/5) →
    (∀ t ∈ Icc (0:ℝ) T, AllCuts (u t) κ B) →
    (∀ t ∈ Icc (0:ℝ) T, Reservoir (u t) c₀) →
    (∀ r ∈ Ioc (0:ℝ) a, Light f r κ ε₀ n₁) →
    (∀ t ∈ Icc (0:ℝ) T, Light (u t) a κ ε₁ n₁) →
    ∀ t ∈ Icc (0:ℝ) T, ∀ r ∈ Ioc (0:ℝ) a, Light (u t) r κ ε n

theorem choose (hγ : VerySoft γ) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hB : 1 ≤ B) (hc : 0 < c₀)
    (hε : 0 < ε) (n : ℕ) :
    ∃ n₁ : ℕ, ∃ ε₀ > (0:ℝ), ∃ ε₁ > (0:ℝ), Carries b γ κ B c₀ ε ε₀ ε₁ n n₁ := by
  have hν : ν₀ < 1 := by linarith only [hγ.1,hk,he]
  have hκ : κ < 3 := by linarith only [hγ.1,hb.exponent.1,he]
  have hk' : 0 < κ := by linarith
  obtain ⟨γ₁,hg,hg'⟩ := exists_between hκ
  obtain ⟨w₀⟩ := indices (show γ₁ ∈ Ico (2:ℝ) 3 from ⟨hk.trans hg.le,hg'⟩) hb.exponent.1
  obtain ⟨μ,hμ⟩ := CriticalBand.loss w₀ hg hb.exponent.1
  obtain ⟨θ,hθ,_,hθ'⟩ := margin hμ zero_lt_one (by positivity : 0 < (n:ℝ)+1)
  have hs : (n:ℝ) < w₀.m/θ := by
    rw [lt_div_iff₀ hθ.growth]
    nlinarith only [hθ',hθ.growth,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hθ.growth.le]
  obtain ⟨G,hG⟩ := charges hb hν
  obtain ⟨C,hC⟩ := slope_exists w₀.n
  obtain ⟨H,hH⟩ := tilt w₀.n
  obtain ⟨U,hplan,hu⟩ := ((design hθ hk' hc hb.lower_pos hB γ G H C).and
    (large_cost (sub_pos.mpr hs) hε 1)).exists
  rw [one_mul,neg_sub] at hu
  obtain ⟨n₁,hp⟩ := exists_nat_gt (order w₀ κ θ)
  have hU := zero_lt_one.trans_le hplan.offset
  refine ⟨n₁,U^(-(w₀.m/θ))/2,by positivity,U^(-(order w₀ κ θ)),by positivity,?_⟩
  intro f S φ u T a hl ha hcuts hF hi hh t ht r hr
  exact exit_weight hplan.offset hs hr.1 hu (hl.density _ ht.1)
    (hplan.cascade hl hb hG hν hk he hc hC hH w₀.index ha hF hcuts hp.le hi hh r hr t ht)

end LogMorrey
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
