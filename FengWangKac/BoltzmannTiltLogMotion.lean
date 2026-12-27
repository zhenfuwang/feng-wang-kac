import FengWangKac.BoltzmannTiltMotion

/-! # From relative increments to logarithmic increments without losing the occupation factor -/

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

theorem log_motion {x y z m : ℝ} (hz : 0 < z) (hx : z ≤ x) (hy : z ≤ y)
    (hc : 0 ≤ C) (hk : 1 ≤ K) (hm : 0 ≤ m) (hp : x-z ≤ x*m)
    (he : |y-x| ≤ C*(x-z)) (hd : log x - log z ≤ K*m) :
    |log y - log x| ≤ 2*K*C*m := by
  have hx' := hz.trans_le hx
  have hy' := hz.trans_le hy
  have hu := he.trans (mul_le_mul_of_nonneg_left hp hc)
  have hl : 2*C*m ≤ 2*K*C*m := by
    linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg hc hm)]
  rw [abs_le]
  constructor
  · rw [neg_le,neg_sub]
    rcases le_total x (2*y) with h|h
    · rw [← log_div hx'.ne' hy'.ne']
      refine (log_le_sub_one_of_pos (div_pos hx' hy')).trans (le_trans ?_ hl)
      rw [sub_le_iff_le_add,div_le_iff₀ hy']
      linarith only [(abs_le.mp hu).1,mul_le_mul_of_nonneg_right h (mul_nonneg hc hm)]
    have hh : 1 ≤ 2*C := by
      apply le_of_mul_le_mul_right _ hx'
      linarith only [h,(abs_le.mp he).1,mul_nonneg hc hz.le]
    have hj := mul_le_mul_of_nonneg_right hh (mul_nonneg (zero_le_one.trans hk) hm)
    linarith only [hd,log_le_log hz hy,hj]
  rw [← log_div hy'.ne' hx'.ne']
  refine (log_le_sub_one_of_pos (div_pos hy' hx')).trans (le_trans ?_ hl)
  rw [sub_le_iff_le_add,div_le_iff₀ hx']
  linarith only [(abs_le.mp hu).2,mul_nonneg hc (mul_nonneg hx'.le hm)]

theorem Law.log_jump (h : Law f Q) (hτ : τ ∈ Icc (0:ℝ) (1/2)) (hij : i ≠ j)
    (hk : 0 ≤ K) (hq : ∀ p, 1+2*Q p ≤ exp K) (X : Configuration n)
    (hc : 0 ≤ C) (hm : Motion Q (extract i j X) (outgoing (extract i j X) σ) C) :
    |jumpDiff i j (correction Q τ) X σ| ≤
      2*(2*(1+2*K))*C*(chance Q τ X i + chance Q τ X j) := by
  have ht := hτ.1
  have hr : 0 < remainder Q τ i j X := one_pos.trans_le (h.bulk_lower ht _ _)
  have hl (Y : Configuration n) : remainder Q τ i j Y ≤ bulk Q τ Finset.univ Y :=
    partition_mono (fun _ => h.weight_nonneg _ ht _) (subset_univ _)
  have hy := hl (collide i j X σ)
  rw [remainder_collide] at hy
  have hx := hr.trans_le (hl X)
  have he : ((Finset.univ : Finset (Fin n)).erase i).erase j = Finset.univ \ ends (i,j) := by
    ext k
    simp [ends]
    tauto
  have hu := occupied_union (w := edgeWeights (weightedPair n τ Q) X)
    (fun _ => h.weight_nonneg _ ht _) Finset.univ i j
  rw [he] at hu
  change 1 - remainder Q τ i j X / bulk Q τ Finset.univ X ≤ chance Q τ X i + chance Q τ X j at hu
  have hp := mul_le_mul_of_nonneg_left hu hx.le
  rw [mul_sub,mul_one,mul_div_cancel₀ _ hx.ne'] at hp
  exact log_motion hr (hl X) hy hc (by linarith only [hk] : 1 ≤ 2*(1+2*K))
    (add_nonneg (h.chance_bounds ht X i).1 (h.chance_bounds ht X j).1) hp
    (h.collision_change ht hij X hm) (h.delete_le ht hτ.2 hk hq hij X)

end Tilt

end Matching

end FengWangKac.Boltzmann
