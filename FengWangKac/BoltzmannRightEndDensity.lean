import FengWangKac.BoltzmannRightEndGlobal
import FengWangKac.BoltzmannMixedDensityLayers

/-! # Only high density levels within the observation ball are needed -/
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

open RibbonPatch Superlevel

/-- The distribution estimate is only imposed above the density that
corresponds to the allowed mass. -/
def Levels (f : Velocity → ℝ) (r b P Y : ℝ) :=
  ∀ x : Velocity, ∀ M ≥ Y*r^(b-3),
    M^P * volume.real (closedBall x r ∩ {v | M < f v}) ≤ Y^P*r^(3+(b-3)*P)

def factor (P : ℝ) := 1 + π*4/3 + sumFactor P

theorem factor_one (hp : 1 < P) : 1 ≤ factor P := by
  have := sumFactor_pos hp
  unfold factor
  linarith only [this,Real.pi_pos]

theorem Levels.peak (h : Levels f r α P Y) (hf : Density f) (hr : 0 < r)
    (hp : 1 < P) (hy : 0 < Y) :
    CapMass.peak f r ≤ factor P*Y*r^α := by
  have hm : 0 < Y*r^(α-3) := by positivity
  refine peak_le fun x => (sample_ball hf hr x).trans ((ball_excess hf hm hr x).trans ?_)
  have hh := MixedDensity.dyadic hf hm hp
    (by positivity : 0 ≤ Y^P*r^(3+(α-3)*P)) (x := x) (R := r)
    (fun n => h x _ (le_mul_of_one_le_left hm.le (one_le_pow₀ (by norm_num))))
  have he : sumFactor P*(Y^P*r^(3+(α-3)*P))*(Y*r^(α-3))^(1-P) =
      sumFactor P*Y*r^α := by
    rw [Real.mul_rpow hy.le (by positivity),← Real.rpow_mul hr.le]
    calc
      _ = sumFactor P*(Y^P*Y^(1-P))*(r^(3+(α-3)*P)*r^((α-3)*(1-P))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hy,← Real.rpow_add hr,show P+(1-P)=1 by ring,
          Real.rpow_one,show 3+(α-3)*P+(α-3)*(1-P)=α by ring]
  rw [he] at hh
  have hc : r^3*r^(α-3) = r^α := by
    rw [← Real.rpow_natCast, Nat.cast_ofNat,← Real.rpow_add hr,show 3+(α-3)=α by ring]
  unfold factor
  unfold excessOn at hh
  linarith only [hh,show 0 ≤ Y*r^α by positivity,
    congrArg (fun v => π*4/3*Y*v) hc]

theorem peak_unit (hf : Density f) (hr : 0 < r) : CapMass.peak f r ≤ 1 :=
  peak_le fun x => (sample_ball hf hr x).trans ((setIntegral_le_integral hf.integrable
    (ae_of_all _ hf.nonneg)).trans_eq hf.mass)

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
