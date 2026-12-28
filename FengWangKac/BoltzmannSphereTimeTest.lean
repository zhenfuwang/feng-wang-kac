import FengWangKac.BoltzmannSphereDissipation
import FengWangKac.BoltzmannVelocitySlices

/-! # Space-time integrability and Fubini for a moving quadratic test -/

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

theorem collision_bound (hf : TwoGaussians f c C a A) (hp : PositiveDensity f)
    (v : Velocity) :
    ‖Q sphereRate f f v‖ ≤ bell (collisionBound C (a/2) (hardScale hardSphere a)) (a/2) v := by
  rw [Q,bell,collisionBound,← integral_const_mul,← integral_mul_const]
  refine norm_integral_le_of_norm_le
    (((gaussian_integrable_velocity (half_pos hf.decay)).const_mul _).mul_const _) ?_
  filter_upwards with w
  refine (hf.hard_generator hp hardSphere_cutoff zero_lt_one le_rfl (v,w)).trans_eq ?_
  simp only [pairBell,energy,mul_add,exp_add]
  ring

theorem time_test (hu : GaussianCurve u T c C a A) (hm : Measurable (Function.uncurry q))
    (hk : ∀ r ∈ Icc 0 T, QuadraticTest (q r) K) :
    Integrable (fun z : ℝ × Velocity => q z.1 z.2 * Q sphereRate (u z.1) (u z.1) z.2)
      ((volume.restrict (Ioc 0 T)).prod volume) := by
  have ha := (hu.bounds 0 (left_mem_Icc.mpr hu.time)).decay
  have hi := energy_bell (half_pos ha) (collisionBound C (a/2) (hardScale hardSphere a))
  refine ((hi.const_mul K).comp_snd (volume.restrict (Ioc 0 T))).mono'
    (hm.mul (measurable_Q sphereRate hu.measurable)).aestronglyMeasurable ?_
  have hh : ∀ᵐ z : ℝ × Velocity ∂(volume.restrict (Ioc 0 T)).prod volume, z.1 ∈ Icc 0 T :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs => Ioc_subset_Icc_self hs)
  filter_upwards [hh] with z hz
  exact (hk z.1 hz).majorant (collision_bound (hu.bounds _ hz) (hu.density _ hz) _)

theorem time_identity (hu : GaussianCurve u T c C a A) (hm : Measurable (Function.uncurry q))
    (hk : ∀ r ∈ Icc 0 T, QuadraticTest (q r) K)
    (hf : ∀ᵐ v ∂volume, f v = ∫ s in (0:ℝ)..T, q s v * Q sphereRate (u s) (u s) v) :
    IntervalIntegrable (fun s => ∫ v, q s v * Q sphereRate (u s) (u s) v) volume 0 T ∧
    (∫ v, f v) = ∫ s in (0:ℝ)..T, ∫ v, q s v * Q sphereRate (u s) (u s) v := by
  have hi := time_test hu hm hk
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hu.time).mpr hi.integral_prod_left,?_⟩
  rw [intervalIntegral.integral_of_le hu.time,integral_integral_swap
    (f := fun s v => q s v * Q sphereRate (u s) (u s) v) hi]
  apply integral_congr_ae
  filter_upwards [hf] with v hv
  rwa [intervalIntegral.integral_of_le hu.time] at hv

end HardRelaxation

end FengWangKac.Boltzmann
