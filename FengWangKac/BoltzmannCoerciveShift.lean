import FengWangKac.BoltzmannCoerciveTranslate

/-! # Continuity of the averages by translation of the kernel -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

theorem LocalBound.tent_bound (hl : LocalBound B R h) (hR : 1 ≤ R) :
    |∫ z, tent z * h z| ≤ B := by
  obtain ⟨U,hu,hp,hb⟩ := hl
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hu.integrable (ae_of_all _ fun z => ?_)).trans hu.le
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (tent_nonneg z)]
  rcases le_total 1 ‖z‖ with hz|hz
  · rw [tent_zero hz,zero_mul]
    exact hp _
  exact (mul_le_of_le_one_left (abs_nonneg _) (tent_one _)).trans (hb z (hz.trans hR))

theorem LocalBound.shift (hl : LocalBound B R h) {u : Velocity} (hu : 1 + ‖u‖ ≤ R) :
    |∫ z, (tent z - tent (u+z)) * h z| ≤ ‖u‖ * B := by
  obtain ⟨U,hU,hp,hb⟩ := hl
  have he := hU.scale (norm_nonneg u)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le he.integrable (ae_of_all _ fun z => ?_)).trans he.le
  rw [Real.norm_eq_abs,abs_mul]
  rcases le_or_gt ‖z‖ R with hz|hz
  · have h₀ := tent_diff z (u+z)
    rw [show z - (u+z) = -u by abel,norm_neg] at h₀
    exact mul_le_mul h₀ (hb z hz) (abs_nonneg _) (norm_nonneg _)
  have h₀ : 1 ≤ ‖z‖ := by linarith only [hu,hz,norm_nonneg u]
  have h₁ : 1 ≤ ‖u+z‖ := by
    have h₂ := norm_sub_le (u+z) u
    rw [add_sub_cancel_left] at h₂
    linarith only [hu,hz,h₂]
  rw [tent_zero h₀,tent_zero h₁,sub_self,abs_zero,zero_mul]
  exact mul_nonneg (norm_nonneg _) (hp z)

theorem shift_average (h : Change T₀) (d : Trial c C a A g f r)
    {u : Velocity} (hu : T₀ u = v - w) :
    average T₀ (signal r f g) v - average T₀ (signal r f g) w =
      ∫ z, (tent z - tent (u+z)) * signal r f g (v+T₀ z) := by
  have hi := trial_average_int h d v
  have hj := (trial_average_int h d w).comp_add_left u
  unfold average
  rw [← integral_add_left_eq_self (fun z => tent z * signal r f g (w + T₀ z)) u,
    ← integral_sub hi hj]
  apply integral_congr_ae
  filter_upwards with z
  rw [h.add,hu,show w+(v-w+T₀ z) = v+T₀ z by abel,sub_mul]

end HardRelaxation

end FengWangKac.Boltzmann
