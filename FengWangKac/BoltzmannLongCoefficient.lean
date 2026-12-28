import FengWangKac.BoltzmannLongAffineSlice

/-! # Rescaling the angular coefficient without changing the time variable -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem scaled_second (b : Angular) (d : ℝ) (e : Direction) :
    (∫ σ, secondWeight (fun s => d*b s) (dot e σ) ∂surface) = d*b.betaTwo := by
  rw [← b.second_integral e,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun σ => by simp only [secondWeight]; ring)

def scaledAngular (b : Angular) (hd : 0 < d) : Angular where
  value s := d*b s
  measurable := measurable_const.mul b.measurable
  nonneg := fun s => mul_nonneg hd.le (b.nonneg s)
  positive := (mul_pos hd b.second_pos).trans_eq (scaled_second b d pole).symm

theorem scaled_folded (hb : b.Folded) (hd : 0 < d) : (scaledAngular b hd).Folded := by
  intro c hc
  exact hb c (fun h => hc (show d*b c = 0 by rw [h,mul_zero]))

theorem scaled_unfolded (b : Angular) (hd : 0 < d) (s : ℝ) :
    unfolded (scaledAngular b hd) s = d * unfolded b s := by
  change (d*b s + d*b (-s))/2 = d*((b s + b (-s))/2)
  ring

theorem scaled_mild (h : MildKernel (unfolded b) γ) (hd : 0 < d) :
    MildKernel (unfolded (scaledAngular b hd)) γ := by
  refine ⟨h.range,unfolded_even _,fun e => ?_,?_⟩
  · filter_upwards [h.positive e] with σ hσ
    rw [scaled_unfolded]
    exact mul_pos hd hσ
  obtain ⟨A,hA,ha⟩ := h.bounds
  refine ⟨d*A,mul_pos hd hA,fun r hr e => ?_⟩
  have he : mildMoment (unfolded (scaledAngular b hd)) γ r e =
      d * mildMoment (unfolded b) γ r e := by
    rw [mildMoment,mildMoment,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun σ => ?_)
    simp only [secondWeight,scaled_unfolded]
    ring
  rw [he,mul_assoc,mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (ha r hr e).1 hd.le,
    mul_le_mul_of_nonneg_left (ha r hr e).2 hd.le⟩

end LongTime

end FengWangKac.Boltzmann
