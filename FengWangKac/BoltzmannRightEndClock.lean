import FengWangKac.BoltzmannRightEndHold

/-! # Observation intervals matched to the angular scale and an upper pressure -/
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

def ratio (ν : ℝ) := (1/2:ℝ)^ν

theorem ratio_mem (hν : 0 < ν) : ratio ν ∈ Ioo (0:ℝ) 1 :=
  ⟨by unfold ratio; positivity,Real.rpow_lt_one (by norm_num) (by norm_num) hν⟩

def waitAt (ν d K : ℝ) (i : ℕ) := d*(MassTime.radius i)^ν/K

theorem wait_pos (hd : 0 < d) (hK : 0 < K) (ν : ℝ) (i : ℕ) :
    0 < waitAt ν d K i := by
  have := radius_pos i
  unfold waitAt
  positivity

theorem wait_le (hd : 0 < d) (hK : 1 ≤ K) (ν : ℝ) (i : ℕ) :
    waitAt ν d K i ≤ d*(MassTime.radius i)^ν :=
  div_le_self (mul_nonneg hd.le (Real.rpow_nonneg (radius_pos i).le _)) hK

theorem wait_small (hd : 0 < d) (hK : 1 ≤ K) (hν : 0 < ν) (i : ℕ) :
    waitAt ν d K i ≤ d :=
  (wait_le hd hK ν i).trans (mul_le_of_le_one_right hd.le
    (Real.rpow_le_one (radius_pos _).le (radius_one _) hν.le))

theorem wait_next (hd : 0 < d) (hK : 0 < K) (hK' : K ≤ B) (ν : ℝ) (i : ℕ) :
    waitAt ν d B (i+1) ≤ ratio ν * waitAt ν d K i := by
  have hr := radius_pos (i+1)
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ d*MassTime.radius (i+1)^ν) hK hK').trans_eq ?_
  rw [show MassTime.radius (i+1) = 1/2*MassTime.radius i by linarith only [twice i],
    Real.mul_rpow (by norm_num) (radius_pos _).le,ratio,waitAt]
  ring

def price (κ ν d : ℝ) := 256*2^κ/((1-ratio ν)*d)

theorem price_pos (hν : 0 < ν) (hd : 0 < d) (κ : ℝ) : 0 < price κ ν d := by
  have := sub_pos.mpr (ratio_mem hν).2
  unfold price
  positivity

/-- Each scale only charges intervals with a fixed endpoint ratio.
The function W can be chosen separately at each finite cutoff. -/
structure Payments (u : ℝ → Velocity → ℝ) (s κ ν d : ℝ) (n : ℕ) (W : ℝ → ℝ) : Prop where
  mono : MonotoneOn W (Icc 0 d)
  pay : ∀ i < n, ∀ a ∈ Ioc (0:ℝ) (d*MassTime.radius i^ν), ∀ L ≥ (0:ℝ),
    (∀ t ∈ Ioc (s+ratio ν*a) (s+a), L ≤ CapMass.peak (u t) (MassTime.radius i)) →
    L*((1-ratio ν)*a) ≤ (W a - W (ratio ν*a))*MassTime.radius i^(κ+ν)

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
