import FengWangKac.BoltzmannTiltRadial
import FengWangKac.BoltzmannSmallChanges

/-! # A cutoff independent bound on the low energy projection -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}

def Below (W : Rate) (M : ℝ) : Prop :=
  ∀ z : Event, W z ≠ 0 → pairSize z.1 ≤ M

def lowCost (b : Angular) (L M : ℝ) :=
  gainGrowth L (2*L*√M) * M * b.betaTwo

def projectionCost (b : Angular) (L C M : ℝ) := lowCost b L M * radialEnvelope C + 1

theorem lowCost_nonneg (b : Angular) (hl : 0 ≤ L) (hm : 0 ≤ M) : 0 ≤ lowCost b L M :=
  mul_nonneg (mul_nonneg (gainGrowth_nonneg hl _) hm) b.second_pos.le

theorem low_excess (hf : LogSlice f c C a A L) (hw : SoftPart b₀ γ W K)
    (hs : SmallChanges W) (hz : Below W M) (hm : 0 ≤ M) (p : Pair) :
    |excess W f p| ≤ lowCost b₀ L M * radialFactor γ (Boltzmann.speed p) := by
  have hl := hf.logControl.nonneg
  by_cases he : pairSize p ≤ M
  · have hd (σ : Direction) (hh : W (p,σ) ≠ 0) :
        2*L*√(pairSize p)*‖shift p σ‖ ≤ 2*L*√M := by
      refine (mul_le_of_le_one_right (by positivity) ((shift_le_deflection p σ).trans
        (hs (p,σ) hh))).trans ?_
      exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt he) (by positivity)
    rw [← angularExcess_eq hf.density hf.continuous hw.axial (hw.bounded.integrable p)]
    refine (hf.gain_bound hw.folded hw.dominated p hd).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left he (gainGrowth_nonneg hl _))
      (angularEnergy_le hw.folded hw.dominated p) (angularEnergy_nonneg W p)
      (mul_nonneg (gainGrowth_nonneg hl _) hm)).trans_eq ?_
    unfold lowCost
    ring
  have he' (σ) : W (p,σ) = 0 := by
    by_contra hn
    exact he (hz (p,σ) hn)
  simp only [excess,he',zero_mul,integral_zero,abs_zero]
  exact mul_nonneg (lowCost_nonneg _ hl hm) (radialFactor_nonneg _ (speed_nonneg _))

theorem low_projection (hf : LogSlice f c C a A L) (hγ : VerySoft γ)
    (hw : SoftPart b₀ γ W K) (hs : SmallChanges W) (hz : Below W M) (hm : 0 ≤ M)
    (v : Velocity) :
    |projection W f v| ≤ lowCost b₀ L M * radialEnvelope C := by
  have hr := (radial_expected hf.density hf.bounds hγ v).scale
    (lowCost_nonneg b₀ hf.logControl.nonneg hm)
  rw [projection,← velocityLaw_integral hf.density (fun w => excess W f (v,w)),
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hr.integrable ?_).trans hr.le
  exact ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (low_excess hf hw hs hz hm (v,w))

end Tilt

end Matching

end FengWangKac.Boltzmann
