import FengWangKac.BoltzmannSwapAxes

/-! # Maxwell duality for real and complex pair tests, including equal input velocities -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}

def IsMaxwell (W : Rate) (g : ℝ → ℝ) :=
  ∀ p : Pair, speed p ≠ 0 → ∀ σ : Direction, W (p,σ) = g (dot (incoming p) σ)

def truncatedAngle (b : Angular) (ε c : ℝ) := if c ≤ cos ε then b c else 0

theorem full_maxwell (b : Angular) : IsMaxwell (full b 0) b := by
  intro p hp σ
  rw [full_eq hp,Real.rpow_zero,one_mul]
  rfl

theorem cutoff_maxwell_kernel (b : Angular) (ε : ℝ) :
    IsMaxwell (cutoff b 0 ε) (truncatedAngle b ε) := by
  intro p hp σ
  simp only [cutoff_eq,le_refl,true_or,and_true,full_maxwell b p hp σ,truncatedAngle]
  rfl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Duality for the full angular integral of any function of the collision pairing. -/
theorem pair_gain_dual (p q : Pair) (Φ : ℝ → ℝ → E) :
    (∫ σ, Φ (dot (incoming p) σ) (pairDot (outgoing p σ) q) ∂surface) =
      ∫ σ, Φ (dot (incoming q) σ) (pairDot (outgoing q σ) p) ∂surface := by
  simp_rw [outgoing_dot,real_inner_comm (center p) (center q),mul_comm (speed q) (speed p)]
  exact angular_swap (incoming p) (incoming q)
    (fun c z => Φ c (2*⟪center p,center q⟫_ℝ + speed p * speed q / 2 * z))

theorem IsMaxwell.pair_move (hw : IsMaxwell W g) (p q : Pair) (σ : Direction) (Φ : ℝ → E) :
    W (p,σ) • (Φ (pairDot (outgoing p σ) q) - Φ (pairDot p q)) =
      g (dot (incoming p) σ) • (Φ (pairDot (outgoing p σ) q) - Φ (pairDot p q)) := by
  by_cases hp : speed p = 0
  · have he : p.1 = p.2 := sub_eq_zero.mp (norm_eq_zero.mp hp)
    rw [unchanged he,sub_self,smul_zero,smul_zero]
  rw [hw p hp]

theorem IsMaxwell.pair_dual (hw : IsMaxwell W g) (p q : Pair) (Φ : ℝ → E) :
    (∫ σ, W (p,σ) • (Φ (pairDot (outgoing p σ) q) - Φ (pairDot p q)) ∂surface) =
      ∫ σ, W (q,σ) • (Φ (pairDot (outgoing q σ) p) - Φ (pairDot q p)) ∂surface := by
  simp_rw [hw.pair_move,pairDot_comm q p]
  exact pair_gain_dual p q (fun c z => g c • (Φ z - Φ (pairDot p q)))

end FengWangKac.Boltzmann
