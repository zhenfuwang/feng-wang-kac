import FengWangKac.InitialDifferenceTest

/-!
# Centered increments of a finite system of parabolic equations

We compare the sum of the squared second differences to a fourth-order
penalty. The residual is paired with the increment before summation,
so the negative squares of the differentiated increments are available
to absorb the coupling among components.
-/

noncomputable section
open Real
open scoped InnerProductSpace

namespace FengWangKac.InitialVectorDifference
open InitialDifference

variable {ι : Type*} [Fintype ι]

def energy (g : ι → ℝ → Velocity → ℝ) (t : ℝ) (x h : Velocity) : ℝ :=
  ∑ i, diff (g i t) x h ^ 2

def quartic (A B : ℝ) (y x h : Velocity) : ℝ :=
  ‖h‖ ^ 4 * (A + B * (‖x-y‖ ^ 2 + ‖h‖ ^ 2))

def test (g : ι → ℝ → Velocity → ℝ) (A B L : ℝ) (y : Velocity)
    (t : ℝ) (x h : Velocity) :=
  energy g t x h - quartic (A + L*t) B y x h

/-- The frame may be chosen independently at each triple (t,x,h). -/
def ComparisonData (g : ι → ℝ → Velocity → ℝ) (D t : ℝ) (x h : Velocity) : Prop :=
  ∃ S b : DiffusionFrame, frameTrace S ≤ D ∧ frameTrace b ≤ D * ‖h‖^2 ∧
    (∑ i, (2 * diff (g i t) x h *
      (deriv (fun s => diff (g i s) x h) t - coupled (g i t) S b x h) -
      2 * ∑ k, (⟪gradient (g i t) (x+h), S k + b k⟫_ℝ +
        ⟪gradient (g i t) (x-h), S k - b k⟫_ℝ - 2 * ⟪gradient (g i t) x, S k⟫_ℝ)^2))
      ≤ D * ‖h‖^4

end FengWangKac.InitialVectorDifference
