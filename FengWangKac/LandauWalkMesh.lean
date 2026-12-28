import FengWangKac.LandauWalkGrowth

/-! # Finite meshes stopped at the first crossing of a density level -/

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

structure Start (R B T : ℝ) (f : Velocity → ℝ) : Prop extends Data R B f where
  level : 0 < B
  time : 0 < T
  strict : ∀ x, f x < B

structure Mesh (𝓜 : Model R) (B T : ℝ) (f : Velocity → ℝ) where
  dt : ℝ
  length : ℕ
  u : ℕ → Velocity → ℝ
  start : Start R B T f
  positive : 0 < dt
  small : dt ≤ 1
  size : dt*B ≤ 1
  horizon : length * dt ≤ T
  initial : u 0 = f
  advance : ∀ j, j < length → u (j+1) = step 𝓜 dt (u j)
  before : ∀ j, j < length → ∀ x, u j x < B
  exit : T < (length+1:ℝ)*dt ∨ ∃ x, B ≤ u length x

namespace Mesh

variable (p : Mesh 𝓜 B T f)

def stop := (p.length:ℝ)*p.dt

theorem stop_mem : p.stop ∈ Icc 0 T :=
  ⟨mul_nonneg (Nat.cast_nonneg _) p.positive.le,p.horizon⟩

theorem active {j : ℕ} (hj : j < p.length) : Data R B (p.u j) := by
  induction j with
  | zero => rw [p.initial]; exact p.start.toData
  | succ j ih =>
    have ha := Nat.lt_of_succ_lt hj
    have hd : Data R (B + p.dt*growth B) (p.u (j+1)) := by
      rw [p.advance j ha]
      exact step_data _ p.positive.le (ih ha)
    exact ⟨hd.smooth,hd.support,fun x => ⟨hd.nonneg x,(p.before _ hj x).le⟩⟩

theorem bound {j : ℕ} (hj : j ≤ p.length) : Data R (B + p.dt*growth B) (p.u j) := by
  cases j with
  | zero =>
    rw [p.initial]
    exact p.start.toData.mono (le_add_of_nonneg_right
      (mul_nonneg p.positive.le (growth_pos p.start.level).le))
  | succ j =>
    rw [p.advance j hj]
    exact step_data _ p.positive.le (p.active hj)

theorem capped {j : ℕ} (hj : j ≤ p.length) : Data R (B + growth B) (p.u j) :=
  (p.bound hj).mono (add_le_add_left (mul_le_of_le_one_left (growth_pos p.start.level).le p.small) _)

theorem crossing (h : p.stop + p.dt ≤ T) : ∃ x, ‖x‖ ≤ R ∧ B ≤ p.u p.length x := by
  have h' : ((p.length:ℝ)+1)*p.dt ≤ T := by simpa [stop,add_mul] using h
  obtain ⟨x,hx⟩ := p.exit.resolve_left (not_lt.mpr h')
  refine ⟨x,le_of_not_gt fun he => ?_,hx⟩
  rw [(p.bound le_rfl).support _ he] at hx
  exact p.start.level.not_ge hx

end Mesh

end Walk

end Landau

end FengWangKac
