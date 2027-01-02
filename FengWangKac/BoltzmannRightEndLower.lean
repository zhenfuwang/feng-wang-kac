import FengWangKac.BoltzmannRightEndIterate
import FengWangKac.BoltzmannTraceLocalLogGlobal

/-! # A logarithmic lower bound at every singular time, from the right -/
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
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace RightEnd
open LocalMass.Interior CriticalBand Sharp.Rosenthal CapMass Partial
open MassTime (radius_pos radius_one twice)
variable {Z₁ : ℝ → ℝ} {k : ℕ} {A₂ A₃ K₁ α₁ V₀ : ℝ}

open CriticalBand.Single

theorem log_size :
    ∀ᶠ n : ℕ in atTop, 0 < -Real.log (MassTime.radius n) ∧
      Real.log (n:ℝ)/2 ≤ Real.log (-Real.log (MassTime.radius n)) := by
  have h : 0 < -Real.log (1/2) := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))
  have ht := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_ge_atTop
    (-2*Real.log (-Real.log (1/2))))] with n hn he
  have hn' : 0 < (n:ℝ) := by positivity
  change -2*Real.log (-Real.log (1/2)) ≤ Real.log (n:ℝ) at he
  rw [MassTime.radius,Real.log_pow,← mul_neg,Real.log_mul hn'.ne' h.ne']
  exact ⟨mul_pos hn' h,by linarith only [he]⟩

theorem lower (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hτ : 0 < τ) :
    ∃ d ∈ Ioc (0:ℝ) τ, ∃ c > (0:ℝ), ∀ s > (0:ℝ), ¬ LocallyBounded u s →
      ∀ᶠ n : ℕ in atTop, ∀ W : ℝ → ℝ, Payments u s κ ν₀ d n W →
        c*Real.log (n:ℝ) < W d-W 0 := by
  have hν : ν₀ < 1 := by linarith only [S.soft.1,he,hk]
  have hν' := hb.exponent.1
  obtain ⟨p⟩ := plan (show κ ∈ Ico (2:ℝ) 3 from
    ⟨hk,by linarith only [S.soft.1,hν',he]⟩) (show ν₀ ∈ Ioo (0:ℝ) 1 from ⟨hν',hν⟩)
  obtain ⟨G,hG⟩ := charges hb hν
  have hcost := cost_nn (ν₀ := ν₀) S.soft (zero_le_one.trans hG.size)
  let d := min τ (1/(1+2*cost γ ν₀ G))
  have hd : 0 < d := lt_min hτ (by positivity)
  have hc : 2*cost γ ν₀ G*d ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1+2*cost γ ν₀ G)).mp
      (show d ≤ 1/(1+2*cost γ ν₀ G) from min_le_right _ _)
    linarith only [h,hd]
  have hp := price_pos hν' hd κ
  have ha := logPower_pos p
  refine ⟨d,⟨hd,min_le_left _ _⟩,logPower p / 2 / price κ ν₀ d,by positivity,?_⟩
  intro s hs hy
  have ht : Tendsto MassTime.radius atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨MassTime.radius_limit,Eventually.of_forall radius_pos⟩
  filter_upwards [log_size,ht.eventually (Single.obstruction p hl hb he hk hs hy)] with n hn hh
  intro W hw
  obtain ⟨x,hx⟩ := hh
  have hm := hx.trans_le (pressure_bound hl hb hν he (by linarith : 0 < κ)
    hG hs.le hd hc hw x)
  rw [Real.rpow_def_of_pos hn.1,Real.exp_lt_exp] at hm
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp]
  linarith only [hm,mul_le_mul_of_nonneg_right hn.2 ha.le]

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
