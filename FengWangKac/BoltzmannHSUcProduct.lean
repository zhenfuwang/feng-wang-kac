import FengWangKac.BoltzmannHSUcProfile
import FengWangKac.BoltzmannContinuationDrift

/-! # Discrete product rule for the shifted collision integral -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {G : ℝ}

def response (G : ℝ) (y : Velocity) (f : Velocity → ℝ) (v : Velocity) :=
  G*f (v+y) - f v

def pulse (G : ℝ) (y z : Velocity) (f : Velocity → ℝ) (v : Velocity) :=
  response G y f v * f (v+z)

theorem mixed_mul (ξ η : Velocity) (p q : ℝ) (f g : Velocity → ℝ) (v : Velocity) :
    mixed ξ η p q (fun w => f w * g w) v =
      mixed ξ η p q f v * g v + f (v+p • ξ+q • η) * mixed ξ η p q g v +
      diff ξ p f (v+q • η) * diff η q g v + diff η q f (v+p • ξ) * diff ξ p g v := by
  unfold mixed diff
  rw [add_right_comm v (q • η) (p • ξ)]
  ring

theorem diff_response (G : ℝ) (y ξ : Velocity) (p : ℝ) (f : Velocity → ℝ) :
    diff ξ p (response G y f) = response G y (diff ξ p f) := by
  funext v
  simp only [response,diff]
  rw [add_right_comm v (p • ξ) y]
  ring

theorem diff_translate (ξ z : Velocity) (p : ℝ) (f : Velocity → ℝ) :
    diff ξ p (fun v => f (v+z)) = fun v => diff ξ p f (v+z) := by
  funext v
  simp only [diff]
  rw [add_right_comm v (p • ξ) z]

theorem pulse_expand (G : ℝ) (y z ξ η : Velocity) (p q : ℝ) (f : Velocity → ℝ) (v : Velocity) :
    mixed ξ η p q (pulse G y z f) v =
      response G y (mixed ξ η p q f) v * f (v+z) +
      response G y f (v+p • ξ+q • η) * mixed ξ η p q f (v+z) +
      response G y (diff ξ p f) (v+q • η) * diff η q f (v+z) +
      response G y (diff η q f) (v+p • ξ) * diff ξ p f (v+z) := by
  unfold pulse
  rw [mixed_mul ξ η p q (response G y f) (fun v => f (v+z))]
  simp_rw [mixed,diff_response,diff_translate]

structure Move (G : ℝ) (y : Velocity) (s : ℝ) (X : Spin) : Prop where
  nonneg : 0 ≤ s
  factor : G ∈ Icc (0:ℝ) 2
  defect : |G-1| ≤ 2*s
  jump : ‖y‖ ≤ 2*s*|X.1|

theorem move (hγ : VerySoft γ) (hs : FoldAngle s) (X : Spin) :
    Move (gainFactor γ s) (recoil s X) s X := by
  have ha := Real.sin_le hs.1.le
  exact ⟨hs.1.le,⟨zero_le_one.trans (hs.gain_ge hγ),hs.gain_le hγ⟩,
    (hs.gain_defect hγ).trans (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact (mul_le_of_le_one_right hs.sin_nonneg (Real.sin_le_one _)).trans ha)
      zero_le_two),
    (hs.recoil_le X).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ha zero_le_two) (abs_nonneg _))⟩

theorem move_neg (hγ : VerySoft γ) (hs : FoldAngle s) (X : Spin) :
    Move (gainFactor γ (-s)) (recoil (-s) X) s X := by
  have hg : gainFactor γ (-s) = gainFactor γ s := by
    rw [gainFactor,neg_div,Real.cos_neg,gainFactor]
  have he : recoil (-s) X = -recoil s X := by
    rw [recoil,recoil,neg_div,Real.tan_neg,neg_smul]
  rw [hg,he]
  have h := move hγ hs X
  exact ⟨h.nonneg,h.factor,h.defect,by rw [norm_neg]; exact h.jump⟩

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann
