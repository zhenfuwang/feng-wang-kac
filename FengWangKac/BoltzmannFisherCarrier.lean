import FengWangKac.BoltzmannFisherDissipation

/-! # Orthogonal decomposition of the logarithmic score and the transported cross term -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The action on a relative derivative when the direction e moves to d.
On the plane of e and d this is the rotation, and on its orthogonal
complement it is multiplication by the scattering cosine. -/
def carry (e d : Direction) (ξ : Velocity) :=
  dot e d • ξ + ⟪ξ,(e:Velocity)⟫_ℝ • (d:Velocity) - ⟪ξ,(d:Velocity)⟫_ℝ • (e:Velocity)

theorem carry_dot (e d : Direction) (v w : Velocity) :
    ⟪carry e d v,w⟫_ℝ = ⟪(e:Velocity),v⟫_ℝ * ⟪(d:Velocity),w⟫_ℝ +
      ⟪cross e v,cross d w⟫_ℝ := by
  rw [carry,inner_sub_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,cross_inner,dot,real_inner_comm v (e:Velocity)]
  ring

theorem carry_adjoint (e d : Direction) (v w : Velocity) :
    ⟪carry e d v,w⟫_ℝ = ⟪v,carry d e w⟫_ℝ := by
  rw [real_inner_comm (carry d e w),carry_dot,carry_dot,real_inner_comm (cross d w),mul_comm]

theorem carry_same (e : Direction) (v : Velocity) : carry e e v = v := by
  rw [carry,dot,real_inner_self_eq_norm_sq,unit_norm,one_pow,one_smul,add_sub_cancel_right]

theorem carry_neg (e d : Direction) (v : Velocity) :
    carry (-e) (-d) (-v) = -carry e d v := by
  change ⟪-(e:Velocity),-(d:Velocity)⟫_ℝ • -v +
    ⟪-v,-(e:Velocity)⟫_ℝ • -(d:Velocity) - ⟪-v,-(d:Velocity)⟫_ℝ • -(e:Velocity) = _
  simp only [inner_neg_left,inner_neg_right,neg_neg,smul_neg,carry,dot]
  abel

theorem carry_bound (e d : Direction) (v : Velocity) : ‖carry e d v‖ ≤ 3*‖v‖ := by
  have h (e : Direction) : |⟪v,(e:Velocity)⟫_ℝ| ≤ ‖v‖ := by
    simpa only [unit_norm,mul_one] using abs_real_inner_le_norm v (e:Velocity)
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  simp only [norm_smul,unit_norm,mul_one,Real.norm_eq_abs]
  linarith only [h e,h d,mul_le_of_le_one_left (norm_nonneg v) (abs_dot e d)]

def parallel (f : Velocity → ℝ) (p : Pair) := logGradient f p.1 + logGradient f p.2

theorem channels (f : Velocity → ℝ) (p : Pair) :
    ‖parallel f p‖^2 + (component f p)^2 + ‖rotation f p‖^2 =
      2*(‖logGradient f p.1‖^2 + ‖logGradient f p.2‖^2) := by
  rw [rotation,cross_norm_sq,unit_norm,component,parallel,difference,
    norm_add_sq_real,norm_sub_sq_real]
  ring

end Fisher

end FengWangKac.Boltzmann
