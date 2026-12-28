import FengWangKac.BoltzmannAppendixWeight

/-! # Uniform initial supremum and mass after division by the Gaussian -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}

open Decay

def startPrice (C d : ℝ) := max (C*polynomialPrice d 8) (tailScale 1)

theorem startPrice_pos (C d : ℝ) : 0 < startPrice C d :=
  (tailScale_pos zero_le_one).trans_le (le_max_right _ _)

theorem initial_profile (hf : Datum f C a L) (hs : s ∈ Ioc (0:ℝ) 1)
    (hd : 0 < d) (ha : s ≤ a-d) (he : δ ∈ Icc (0:ℝ) 1) (v : Velocity) :
    δ*tailScale s * tail 8 v ≤ profile s (approximation f s δ) v ∧
    profile s (approximation f s δ) v ≤ startPrice C d * tail 8 v := by
  rw [approximation,profile_mix,profile_tail]
  have hi := (tail_pos 8 v).le
  constructor
  · rw [mix,mul_assoc]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr he.2)
      (mul_nonneg (exp_pos _).le (hf.density.pos v).le))
  exact mix_upper he ((profile_decay hf ha hd 8 v).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hi))
    (mul_le_mul_of_nonneg_right ((tailScale_mono hs.1.le hs.2).trans (le_max_right _ _)) hi)

theorem initial_cap (hf : Datum f C a L) (hs : s ∈ Ioc (0:ℝ) 1)
    (hd : 0 < d) (ha : s ≤ a-d) (he : δ ∈ Icc (0:ℝ) 1) (v : Velocity) :
    profile s (approximation f s δ) v ≤ startPrice C d :=
  (initial_profile hf hs hd ha he v).2.trans
    (mul_le_of_le_one_right (startPrice_pos _ _).le (tail_one _ _))

theorem initial_mass (hf : Datum f C a L) (hs : s ∈ Ioc (0:ℝ) 1)
    (hd : 0 < d) (ha : s ≤ a-d) (he : δ ∈ Icc (0:ℝ) 1) :
    Expected volume (profile s (approximation f s δ)) (startPrice C d * ∫ v, tail 8 v) := by
  have hp := mix_density hf.density (tail_density hs.1.le) he
  have hc := profile_continuous s
    ((hf.mix (tail_datum hs) he).smooth.continuous)
  have hi := (tail_int (show 4 ≤ 8 by decide)).const_mul (startPrice C d)
  have hj : Integrable (profile s (approximation f s δ)) := by
    refine hi.mono' hc.aestronglyMeasurable (ae_of_all _ fun v => ?_)
    rw [Real.norm_of_nonneg (show 0 ≤ profile s (approximation f s δ) v from
      mul_nonneg (exp_pos _).le (hp.pos v).le)]
    exact (initial_profile hf hs hd ha he v).2
  exact ⟨hj,(integral_mono hj hi (fun v => (initial_profile hf hs hd ha he v).2)).trans_eq
    (integral_const_mul _ _)⟩

end Appendix

end FengWangKac.Boltzmann
