import FengWangKac.LandauCutInitialFloor

/-! # Compactly supported approximations of the original initial density -/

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
namespace Cut

open Walk
variable {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ} {ι : Type*} [Fintype ι]

def extent (n : ℕ) := (n:ℝ)+1

theorem extent_ge (n : ℕ) : 1 ≤ extent n := le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem extent_pos (n : ℕ) : 0 < extent n := zero_lt_one.trans_le (extent_ge _)

theorem extent_limit : Tendsto extent atTop atTop :=
  tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

def initial (n : ℕ) (f : Velocity → ℝ) (x : Velocity) :=
  bernsteinCutoff (extent n) x * SmoothProfile.average n f x

theorem initial_limit (hf : InitialDensity a f) (x : Velocity) :
    Tendsto (fun n => initial n f x) atTop (𝓝 (f x)) := by
  refine (SmoothProfile.average_limit hf.continuous x).congr' ?_
  filter_upwards [extent_limit.eventually (eventually_ge_atTop ‖x‖)] with n hn
  rw [initial,bernsteinCutoff_one (extent_pos n) hn,one_mul]

theorem initial_lower (hf : InitialDensity a f) (n : ℕ) :
    Lower (initial n f) (extent n) (lowerMass a) (4*a.L₁) := by
  intro x hx
  rw [initial,bernsteinCutoff_one (extent_pos n) hx,one_mul]
  exact (average_range hf n x).1

theorem initial_start (hf : InitialDensity a f) (hb : a.L₀ < B) (ht : 0 < T) (n : ℕ) :
    Start (2*extent n) B T (initial n f) := by
  have hm := lowerMass_pos a
  have hh (x) : initial n f x ∈ Icc (0:ℝ) a.L₀ := by
    have ha := average_range hf n x
    have hk := bernsteinCutoff_range (extent n) x
    have hl : 0 ≤ SmoothProfile.average n f x := le_trans (by positivity) ha.1
    exact ⟨mul_nonneg hk.1 hl,(mul_le_of_le_one_left hl hk.2).trans ha.2⟩
  refine ⟨⟨(bernsteinCutoff_smooth _).mul (SmoothProfile.average_smooth hf.continuous _),
    ?_,fun x => ⟨(hh x).1,(hh x).2.trans hb.le⟩⟩,
    a.gaussian_pos.trans hb,ht,fun x => (hh x).2.trans_lt hb⟩
  intro x hx
  rw [initial,cutoff_zero (extent_pos n) hx,zero_mul]

end Cut

end Landau

end FengWangKac
