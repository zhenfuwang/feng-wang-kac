import FengWangKac.LandauWalkJoint

/-! # Exact integration of the discrete rate on each time cell -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {S : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Walk

variable {W : Field} {F G : Params → ℝ} {θ : Params}
variable {μ : Measure Velocity} {g₀ g₁ : Velocity → Velocity → ℝ}
variable {𝓜 : Model R}
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {Z : Limit 𝓜 B T f}

namespace Mesh

variable (p : Mesh 𝓜 B T f)

def speed (x : Velocity) (t : ℝ) := rate 𝓜 p.dt (p.curve t) x

theorem speed_measurable (x : Velocity) : Measurable (p.speed x) :=
  (measurable_of_countable (fun n => rate 𝓜 p.dt (p.u n) x)).comp p.index_mono.measurable

theorem speed_integrable (x : Velocity) (s t : ℝ) :
    IntervalIntegrable (p.speed x) volume s t := by
  obtain ⟨C,_,hc⟩ := rate_bound 𝓜 p.start
  rw [intervalIntegrable_iff,uIoc]
  refine (integrable_const C).mono' (p.speed_measurable x).aestronglyMeasurable ?_
  exact ae_of_all _ fun r => (Real.norm_eq_abs _).trans_le (hc p _ (p.index_le r) x)

theorem index_at (hj : n ≤ p.length)
    (ht : t ∈ Ico (n*p.dt) ((n+1:ℕ)*p.dt)) : p.index t = n := by
  have hl := (le_div_iff₀ p.positive).mpr ht.1
  have hu := (div_lt_iff₀ p.positive).mpr ht.2
  have he := (Nat.floor_eq_iff ((Nat.cast_nonneg n).trans hl)).mpr
    ⟨hl,by simpa using hu⟩
  exact (congrArg (min p.length) he).trans (min_eq_right hj)

theorem cell (hj : n < p.length) (x : Velocity) :
    (∫ t in n*p.dt..(n+1:ℕ)*p.dt, p.speed x t) = p.u (n+1) x - p.u n x := by
  have hs : n*p.dt ≤ (n+1:ℕ)*p.dt :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) p.positive.le
  have he : p.speed x =ᵐ[volume.restrict (Ico (n*p.dt) ((n+1:ℕ)*p.dt))]
      (fun _ => rate 𝓜 p.dt (p.u n) x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    rw [speed,curve,p.index_at hj.le ht]
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc] at he
  rw [intervalIntegral.integral_of_le hs,integral_congr_ae he,← intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_const,smul_eq_mul,p.increment hj,Nat.cast_succ]
  ring

end Mesh

end Walk

end Landau

end FengWangKac
