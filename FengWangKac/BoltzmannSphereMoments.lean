import FengWangKac.BoltzmannSphereTimeTest
import FengWangKac.BoltzmannLongInvariants

/-! # Conservation of energy and momentum for integral hard sphere solutions -/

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
variable {x y z x' y' z' U B' N P Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}
variable {scale : ℕ → ℝ} {seq' : ℕ → Velocity → ℝ}

theorem conserved_test (hu : GaussianCurve u T c C a A)
    (hq : SolvesCutoff sphereRate u T) (h : QuadraticTest ψ K)
    (hi : ∀ e, collisionChange ψ e = 0) :
    (∫ v, ψ v * u T v) = ∫ v, ψ v * u 0 v := by
  have ht := right_mem_Icc.mpr hu.time
  have hz := left_mem_Icc.mpr hu.time
  have he : ∀ᵐ v ∂volume, ψ v * u T v - ψ v * u 0 v =
      ∫ s in (0:ℝ)..T, ψ v * Q sphereRate (u s) (u s) v := by
    filter_upwards [hq] with v hv
    rw [← mul_sub,hv T ht,add_sub_cancel_left,intervalIntegral.integral_const_mul]
  apply sub_eq_zero.mp
  rw [← integral_sub (test_int (hu.bounds _ ht) (hu.slice T) h)
      (test_int (hu.bounds _ hz) (hu.slice 0) h),
    (time_identity (q := fun _ => ψ) hu (h.measurable.comp measurable_snd)
      (fun _ _ => h) he).2,intervalIntegral.integral_of_le hu.time]
  exact setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
    weak_invariant (hu.bounds r (Ioc_subset_Icc_self hr)) (hu.slice r) h hi

theorem moments_eq (hu : GaussianCurve u T c C a A) (hq : SolvesCutoff sphereRate u T) :
    SameMoments (u T) (u 0) := by
  refine ⟨(hu.density T (right_mem_Icc.mpr hu.time)).mass.trans
    (hu.density 0 (left_mem_Icc.mpr hu.time)).mass.symm,fun w => ?_,?_⟩
  · apply conserved_test hu hq (momentum_test w)
    intro x
    rw [collisionChange,← inner_add_left,after,before,momentum,inner_add_left]
    ring
  apply conserved_test hu hq energy_test
  intro x
  have he := energy_outgoing x.1 x.2
  unfold energy at he
  rw [collisionChange,after,before,he]
  ring

end HardRelaxation

end FengWangKac.Boltzmann
