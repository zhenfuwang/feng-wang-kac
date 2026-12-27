import FengWangKac.BoltzmannBKWProfile
import FengWangKac.BoltzmannPovznerGeometry
import FengWangKac.BoltzmannAngularTensor

/-! # Exact angular average of the product of outgoing squared speeds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann.BKW


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {x₁ y₁ : ℝ}

def gram (p : Pair) := ‖p.1‖^2*‖p.2‖^2 - ⟪p.1,p.2⟫_ℝ^2
def shape (p : Pair) := imbalance p^2/4 - gram p/2
def change (p : Pair) (σ : Direction) :=
  (imbalance p^2 - speed p^2 * projected (p.1+p.2) σ^2)/4

theorem incoming_imbalance (p : Pair) :
    imbalance p = speed p * projected (p.1+p.2) (incoming p) := by
  rw [imbalance_inner,projected,← real_inner_smul_right,relative_eq]

theorem transverse_gram (p : Pair) :
    speed p^2 * (‖p.1+p.2‖^2 - projected (p.1+p.2) (incoming p)^2) = 4*gram p := by
  rw [mul_sub,← mul_pow (speed p) (projected _ _),← incoming_imbalance,speed,relative,norm_sub_sq_real,
    norm_add_sq_real,imbalance,gram]
  ring

theorem outgoing_change (p : Pair) (σ : Direction) :
    ‖(outgoing p σ).1‖^2 * ‖(outgoing p σ).2‖^2 - ‖p.1‖^2 * ‖p.2‖^2 = change p σ := by
  have he (q : Pair) : ‖q.1‖^2 * ‖q.2‖^2 = (energy q^2 - imbalance q^2)/4 := by
    unfold energy imbalance
    ring
  rw [he,he,energy_outgoing,imbalance_inner (outgoing p σ),momentum,relative_outgoing,
    real_inner_smul_right,change,projected]
  ring

theorem change_average (hb : b.Cutoff) (p : Pair) :
    (∫ σ, change p σ ∂angleLaw b (incoming p)) = b.variance * shape p := by
  haveI := angleLaw_prob hb (incoming p)
  have hi := projected_integrable hb (incoming p) (p.1+p.2)
  unfold change
  rw [integral_div,integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul,
    projected_second hb,integral_const,shape]
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  have he : speed p^2 * projected (p.1+p.2) (incoming p)^2 = imbalance p^2 := by
    rw [← mul_pow,← incoming_imbalance]
  linarith only [congrArg (b.variance * ·) (transverse_gram p),
    congrArg (b.variance * ·) he,he]

theorem change_rate (b : Angular) (p : Pair) (σ : Direction) :
    full b 0 (p,σ) * change p σ = b (dot (incoming p) σ) * change p σ := by
  by_cases hp : speed p = 0
  · simp [change,incoming_imbalance,hp]
  rw [full_maxwell b p hp σ]

theorem change_integral (hb : b.Cutoff) (p : Pair) :
    (∫ σ, full b 0 (p,σ) * change p σ ∂surface) = b.betaTwo * shape p := by
  simp_rw [change_rate]
  have he := scaled_angleLaw hb (incoming p) (change p)
  simp only [smul_eq_mul,change_average hb,← mul_assoc,hb.mass_variance] at he
  exact he.symm

end FengWangKac.Boltzmann.BKW
