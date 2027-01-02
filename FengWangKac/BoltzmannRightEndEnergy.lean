import FengWangKac.BoltzmannRightEndObservations
import FengWangKac.BoltzmannLocalFisherPhysicalUniform

/-! # Density gradients on right angular cones and the necessary bounds at regular times -/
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

open LocalFisher Sharp.Sobolev Comparison.GradientChaos
open Appendix.Regularized Appendix.ClassicalUpgrade.HigherOrder.Spacetime Partial.Smoothing

def Energy (f : Velocity → ℝ) (r α Y : ℝ) := ∀ x : Velocity,
  (∫ v in closedBall x (4*r), field (canonical f) v) ≤ Y*r^(α-2)

theorem Energy.shifts (h : Energy f r α Y) (hf : Density f)
    (hg : SobolevSlice f (canonical f)) (hr : 0 < r) :
    Shifts f r α Y := by
  intro x z hz
  refine (physical_shift hf hg hr hz x).le.trans
    ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 2) (h x)
      (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg r)).trans_eq ?_)
  rw [mul_left_comm,← Real.rpow_two,← Real.rpow_add hr,show 2+(α-2)=α by ring]

theorem to_shifts (h : Observed Energy u s κ ν) (hl : S.Limit φ u)
    (hs : 0 ≤ s) : Observed Shifts u s κ ν := by
  obtain ⟨τ,hτ,h⟩ := h
  refine ⟨τ,hτ,fun c hc => (h c hc).mono ?_⟩
  rintro n ⟨Y,hy,hm,hw,hi⟩
  refine ⟨Y,hy,hm,?_,hi⟩
  filter_upwards [hw,ae_restrict_mem measurableSet_Ioc] with t ht ht'
  intro i hi hh
  have ht₀ := hs.trans ht'.1.le
  exact (ht i hi hh).shifts (hl.density _ ht₀) (hl.canonical_slice ht₀) (radius_pos i)

theorem energy_window (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ) (hs : 0 < s) (h : LocallyBounded u s) :
    ∃ τ > (0:ℝ), ∃ B ≥ (1:ℝ), ∀ t ∈ Ioc s (s+τ), ∀ r > (0:ℝ),
      Energy (u t) r (κ+ν₀) B := by
  have hν : ν₀ < 1 := by linarith [S.soft.1]
  have ha : κ+ν₀ ∈ Ico (2:ℝ) 3 :=
    ⟨by linarith [hb.exponent.1],by linarith [S.soft.1]⟩
  obtain ⟨a,T,ht,ha₀,_,hz⟩ := FullRange.chart hν hb hl ((Superlevel.regular_def hs).mpr h)
  obtain ⟨M,_,hm⟩ := hz 0 3
  let K := max (π*4/3*((1+M)^2/4)) (Fisher.information f/4)
  refine ⟨T-s,sub_pos.mpr ht.2,max 1 (4*K*4^(κ+ν₀-2)),le_max_left _ _,?_⟩
  intro t h' r hr x
  have ht' : t ∈ Icc a T := ⟨ht.1.le.trans h'.1.le,by linarith only [h'.2]⟩
  have hp := ha₀.le.trans ht'.1
  have hh (n : ℕ) : (∫ v in closedBall x (4*r),
      energyDensity (amplitude (S.path (φ n) t)) v) ≤ K*(4*r)^(κ+ν₀-2) := by
    obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) hp
    exact on_ball hf (hm n t ht').jet (S.information _ hp) ha (by positivity) x
  refine (lower_ball hl hp (hl.canonical_slice hp) (Frequently.of_forall hh)).trans ?_
  rw [Real.mul_rpow (by norm_num) hr.le,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end RightEnd
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
