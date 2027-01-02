import FengWangKac.BoltzmannSeedFloorCore

/-! # Expansion at large radii with a common angular cost -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace Seed
open Relaxation

theorem expand (hu : LogSolution b γ u T c C a A L)
    (hb : Bounds b B l ν₀) (hB : 0 < B) (hγ : VerySoft γ)
    (hG : ∀ t ∈ Icc (0:ℝ) T, CapMass.Growth (u t) 0 K 2) (hK : 1 ≤ K)
    (hδ : δ ∈ Ioc (0:ℝ) 1) (hY : Y ∈ Ioc (0:ℝ) (1/8))
    (hc : Y+2*charge B K*Y < angularDensity l ν₀*δ*Spread.boost/80)
    (hs : 0 ≤ s) (hR : 1 ≤ R) (hm : m ∈ Ioc (0:ℝ) 1)
    (he : ε ∈ Ioc (0:ℝ) (1/32)) (hi : CoreOn u s T R m) :
    CoreOn u (s+δ*ε) T (Spread.outer (2*ε) R) (Y*m^2*ε^6) := by
  intro t ht v hv
  have hY' := hY.1
  have hm' := hm.1
  have he' := he.1
  have hδ' := hδ.1
  have hR' : 0 < R := by linarith
  have hw := hR.trans (radius_grows hR'.le (by linarith [he.2] : ε ≤ 1/16))
  have hx : Y*m^2*ε^6 ≤ Y*m^2*ε^5 * Spread.cap (Spread.outer ε R) v := by
    rw [pow_succ ε 5,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (inside_cap hR he' he.2 hv) (by positivity)
  have hb' := Spread.boost_pos
  have hp := charge_pos hB hK
  have hw' : curvature (Spread.outer ε R) ≤ 2 := by
    unfold curvature
    have hi : 1 ≤ (Spread.outer ε R)^2 := one_le_pow₀ hw
    linarith only [inv_le_one_of_one_le₀ hi]
  have hr := mul_le_mul_of_nonneg_left hw' (by positivity : 0 ≤ Y*m^2*ε^5)
  have hp' := timed_cost (by positivity : 0 ≤ 2*charge B K) hY' hδ hc hm' he
  have hc' : Y*m^2*ε^5/(δ*ε) + charge B K*(Y*m^2*ε^5*curvature (Spread.outer ε R)) <
      angularDensity l ν₀*(ε/20)*(Spread.boost*m^2*ε^3)/4 := by
    linarith only [hp',mul_le_mul_of_nonneg_left hr hp.le]
  have hg (x) (hxt : x ∈ Icc s T) (w : Velocity) (hw₀ : ‖w-(0:Velocity)‖ < Spread.outer ε R)
      (d) (hd : d ∈ Icc (0:ℝ) (Y*m^2*ε^5*curvature (Spread.outer ε R))) :
      Gain γ (u x) w d (ε/20) (Spread.boost*m^2*ε^3) := by
    have hf := hu.slice x ⟨hs.trans hxt.1,hxt.2⟩
    rw [sub_zero] at hw₀
    refine large_gain (Spread.background hf) hγ hm'.le (hi x hxt) hR he' he.2 hw₀.le hd.1 ?_
    have hi := height_limit (show 2*Y ∈ Ioc (0:ℝ) (1/4) from
      ⟨by positivity,by linarith [hY.2]⟩) hm he 5
    linarith only [hd.2,hr,hi]
  have h := Seed.ramp hu hb hγ hG hK hs (one_pos.trans_le hw) (by positivity) (by positivity)
    (by positivity) (by linarith [he.2]) (by positivity) hc' hg ht v
  rw [sub_zero] at h
  exact hx.trans h

end Seed
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity
