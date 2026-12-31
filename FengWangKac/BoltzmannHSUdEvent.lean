import FengWangKac.BoltzmannHSUdCross

/-! # The angular response of the third difference at a maximum -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.Third
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
def error (M h s : ℝ) :=
  9260*M^2*h^2*s^2 + 864*M^2*h*min (s^2) (h^2)

theorem error_nonneg (M s : ℝ) (hh : 0 ≤ h) : 0 ≤ error M h s := by
  unfold error
  positivity

def loss (x y z : Velocity) (f : Velocity → ℝ) (v : Velocity) (s : ℝ) (X : Spin) :=
  (cube x y z f v - cube x y z f (v+recoil s X)) * f (partner v X)

theorem cross_third (hf : Second 8 f M) (m : Mesh x y z h) (hγ : VerySoft γ)
    (hs : FoldAngle s) (X : Spin) (v w : Velocity) :
    mirror γ s X f v * cube x y z f w ≤ 9252*M^2*h^2*s^2*(spinWeight X*tail 8 w) := by
  have hi := mirror_bound hf hγ hs X v
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul hi (cube_bound hf m w) (abs_nonneg _)
    ((abs_nonneg _).trans hi)).trans_eq (by ring)

set_option maxHeartbeats 600000 in
theorem paired_bound (hf : Second 8 f M) (hn : ∀ w, 0 ≤ f w) (m : Mesh x y z h)
    (hm : ∀ w, cube x y z f w ≤ cube x y z f v) (hγ : VerySoft γ) (hs : FoldAngle s)
    (X : Spin) :
    cube x y z (paired γ s X f) v + loss x y z f v s X ≤
      error M h s * (spinWeight X*tail 8 (partner v X)) := by
  have ha : Mesh y x z h := ⟨m.scale,m.second,m.first,m.third⟩
  have hb : Mesh z x y h := ⟨m.scale,m.third,m.first,m.second⟩
  change cube x y z (fun u => mirror γ s X f u * f (partner u X)) v + _ ≤ _
  rw [cube_mul,mirror_cube]
  simp only [cube,hop,loss,error]
  have h₀ := principal hf hn m hm hγ hs X
  have h₁ := cross_first hf m hγ hs X (v+x) (partner v X)
  have h₂ := cross_first hf ha hγ hs X (v+y) (partner v X)
  have h₃ := cross_first hf hb hγ hs X (v+z) (partner v X)
  have h₄ := cross_second hf hb hγ hs X (v+x+y) (partner v X)
  have h₅ := cross_second hf ha hγ hs X (v+x+z) (partner v X)
  have h₆ := cross_second hf m hγ hs X (v+y+z) (partner v X)
  have h₇ := cross_third hf m hγ hs X (v+x+y+z) (partner v X)
  simp only [cube,crossCost] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

end Appendix.ClassicalUpgrade.Third
end FengWangKac.Boltzmann
