import FengWangKac.BoltzmannLongCoefficient

/-! # Covariance of pair collisions and the gain ratio under velocity rescaling -/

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

def affinePair (w : Velocity) (r : ℝ) (p : Pair) : Pair :=
  (affineVelocity w r p.1,affineVelocity w r p.2)

theorem affine_speed (w : Velocity) (hr : 0 < r) (p : Pair) :
    speed (affinePair w r p) = r*speed p :=
  affine_sub w p.1 p.2 hr

theorem affine_incoming (w : Velocity) (hr : 0 < r) (p : Pair) :
    incoming (affinePair w r p) = incoming p := by
  by_cases hp : speed p = 0
  · simp [incoming,affine_speed w hr,hp]
  have he : speed (affinePair w r p) ≠ 0 := by
    rw [affine_speed w hr]
    exact mul_ne_zero hr.ne' hp
  apply Subtype.ext
  rw [incoming_eq he,incoming_eq hp,affine_speed w hr,mul_inv_rev]
  have hh : relative (affinePair w r p) = r • relative p := by
    simp only [relative,affinePair,affineVelocity,add_sub_add_left_eq_sub,smul_sub]
  rw [hh,mul_smul,inv_smul_smul₀ hr.ne']

theorem affine_outgoing (w : Velocity) (hr : 0 < r) (p : Pair) (σ : Direction) :
    outgoing (affinePair w r p) σ = affinePair w r (outgoing p σ) := by
  rw [outgoing,affine_speed w hr]
  apply Prod.ext <;> simp only [affinePair,affineVelocity,assemble,center,outgoing]
    <;> module

theorem affine_product (w : Velocity) (r : ℝ) (f : Velocity → ℝ) (p : Pair) :
    product (rescale w r f) (rescale w r f) p = (r^3)^2 * product f f (affinePair w r p) := by
  simp only [product,rescale,affinePair]
  ring

theorem affine_ratio (w : Velocity) (hr : 0 < r) (f : Velocity → ℝ) (p : Pair) (σ : Direction) :
    gainRatio (rescale w r f) (p,σ) = gainRatio f (affinePair w r p,σ) := by
  simp only [gainRatio,after,before,affine_product,affine_outgoing w hr]
  exact mul_div_mul_left _ _ (by positivity)

theorem affine_rate (w : Velocity) (hr : 0 < r) (b : Angular) (γ : ℝ)
    (p : Pair) (σ : Direction) :
    full (scaledAngular b (Real.rpow_pos_of_pos hr γ)) γ (p,σ) =
      full b γ (affinePair w r p,σ) := by
  by_cases hp : speed p = 0
  · simp [full,isotropic,affine_speed w hr,hp]
  have he : speed (affinePair w r p) ≠ 0 := by
    rw [affine_speed w hr]
    exact mul_ne_zero hr.ne' hp
  rw [full_eq hp,full_eq he,affine_speed w hr,Real.mul_rpow hr.le (speed_nonneg _),
    cosine,cosine,affine_incoming w hr]
  change speed p ^ γ * (r^γ * b _) = _
  ring

end LongTime

end FengWangKac.Boltzmann
