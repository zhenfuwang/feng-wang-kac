import FengWangKac.BoltzmannTiltSliceDecay

/-! # A relative estimate and a Gaussian remainder for the unbounded small-change operator -/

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
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

theorem small_low (hf : LogSlice f c C a A L) (hb : b₀.Folded)
    (hw : ∀ z, W z ≤ full b₀ γ z) (hs : SmallChanges W) (he : energy p₀ ≤ R^2) :
    |angularExcess W f p₀| ≤ lowCost b₀ L (2+R^2) * radialFactor γ (Boltzmann.speed p₀) := by
  have hl := hf.logControl.nonneg
  have hj : pairSize p₀ ≤ 2+R^2 := by unfold pairSize; linarith only [he]
  have hd (σ : Direction) (hh : W (p₀,σ) ≠ 0) :
      2*L*√(pairSize p₀)*‖shift p₀ σ‖ ≤ 2*L*√(2+R^2) := by
    refine (mul_le_of_le_one_right (by positivity) ((shift_le_deflection p₀ σ).trans
      (hs (p₀,σ) hh))).trans ?_
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt hj) (by positivity)
  refine (hf.gain_bound hb hw p₀ hd).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hj (gainGrowth_nonneg hl _))
    (angularEnergy_le hb hw p₀) (angularEnergy_nonneg W p₀)
    (mul_nonneg (gainGrowth_nonneg hl _) (by positivity))).trans_eq ?_
  unfold lowCost
  ring

theorem small_pointwise (hf : LogSlice f c C a A L) (hb : b₀.Folded)
    (hw : ∀ z, W z ≤ full b₀ γ z) (hs : SmallChanges W) (R : ℝ) (x y : Velocity) :
    |densityExcess W f (x,y)| ≤
      (lowCost b₀ L (2+R^2)*f x)*(radialFactor γ (Boltzmann.speed (x,y))*f y) +
      fluxWeight b₀ L C a R x * weightedRadial (a/4) γ x y := by
  have hp := hf.density.pos x
  have hq := hf.density.pos y
  have hl := hf.logControl.nonneg
  have ha := hf.bounds.decay
  rcases le_total (energy (x,y)) (R^2) with he|he
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (fluxWeight_nonneg _ hl _ ha _ _)
      (weightedRadial_nonneg _ _ _ _))
    rw [densityExcess,abs_mul,abs_of_pos (product_pos hf.density _)]
    refine (mul_le_mul_of_nonneg_right (small_low hf hb hw hs he)
      (product_pos hf.density _).le).trans_eq ?_
    simp only [product]
    ring
  exact le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg
    (lowCost_nonneg _ hl (by positivity)) hp.le) (mul_nonneg
    (radialFactor_nonneg _ (speed_nonneg _)) hq.le)) (flux_weighted hf hb hw he)

theorem small_integral (hf : LogSlice f c C a A L) (hb : b₀.Folded) (hγ : VerySoft γ)
    (hw : ∀ z, W z ≤ full b₀ γ z) (hs : SmallChanges W) (R : ℝ) (x : Velocity) :
    |∫ y, densityExcess W f (x,y)| ≤ projectionCost b₀ L C (2+R^2)*f x +
      fluxPrice b₀ L C a * farScale a R * weight (a/8) x := by
  have hp := hf.density.pos x
  have hl := hf.logControl.nonneg
  have ha := hf.bounds.decay
  have hu := radial_expected hf.density hf.bounds hγ x
  have hi : Expected volume (fun y => radialFactor γ (Boltzmann.speed (x,y))*f y)
      (radialEnvelope C) :=
    ⟨(velocityLaw_integrable hf.density).mp hu.integrable,by
      rw [← velocityLaw_integral hf.density (fun y => radialFactor γ (Boltzmann.speed (x,y)))]
      exact hu.le⟩
  have hj := (weightedRadial_mean (by positivity : 0 < a/4) hγ x).scale
    (fluxWeight_nonneg b₀ hl C ha R x)
  have ht := (hi.scale (mul_nonneg (lowCost_nonneg b₀ hl
    (by positivity : 0 ≤ 2+R^2)) hp.le)).add hj
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ht.integrable ?_).trans (ht.le.trans ?_)
  · filter_upwards with y
    rw [Real.norm_eq_abs]
    exact small_pointwise hf hb hw hs R x y
  unfold projectionCost fluxWeight fluxPrice
  linarith only [hp]

end Tilt

end Matching

end FengWangKac.Boltzmann
