import FengWangKac.LandauWalkUniform
import FengWangKac.LandauWalkStop

/-! # Frozen extensions and comparison of discrete and continuous clocks -/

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

namespace Mesh

variable (p : Mesh 𝓜 B T f)

def index (t : ℝ) := min p.length ⌊t/p.dt⌋₊
def stamp (t : ℝ) := (p.index t:ℝ)*p.dt
def curve (t : ℝ) := p.u (p.index t)

theorem index_le (t : ℝ) : p.index t ≤ p.length := min_le_left _ _

theorem index_mono : Monotone p.index :=
  fun _ _ h => min_le_min le_rfl (Nat.floor_mono (div_le_div_of_nonneg_right h p.positive.le))

@[simp] theorem initial_curve : p.curve 0 = f := by simp [curve,index,p.initial]

theorem after (ht : p.stop ≤ t) : p.index t = p.length :=
  min_eq_left (Nat.le_floor ((le_div_iff₀ p.positive).mpr ht))

theorem stamp_le (ht : 0 ≤ t) : p.stamp t ≤ t :=
  (le_div_iff₀ p.positive).mp (le_trans (Nat.cast_le.mpr (min_le_right _ _))
    (Nat.floor_le (div_nonneg ht p.positive.le)))

theorem gap (ht : t ≤ p.stop) : t < p.stamp t + p.dt := by
  have he : p.index t = ⌊t/p.dt⌋₊ := min_eq_right
    (Nat.floor_le_of_le ((div_le_iff₀ p.positive).mpr ht))
  rw [stamp,he]
  have h := (div_lt_iff₀ p.positive).mp (Nat.lt_floor_add_one (t/p.dt))
  simpa [add_mul] using h

theorem elapsed (hs : 0 ≤ s) (hst : s ≤ t) :
    ((p.index t - p.index s : ℕ):ℝ)*p.dt ≤ (t-s) + p.dt := by
  rw [Nat.cast_sub (p.index_mono hst),sub_mul]
  change p.stamp t - p.stamp s ≤ _
  rcases le_total s p.stop with h|h
  · linarith [p.gap h,p.stamp_le (hs.trans hst)]
  rw [stamp,stamp,p.after h,p.after (h.trans hst),sub_self]
  exact add_nonneg (sub_nonneg.mpr hst) p.positive.le

theorem curve_data (t : ℝ) : Data R (B + p.dt*growth B) (p.curve t) :=
  p.bound (p.index_le t)

theorem stopped (h : p.stop + p.dt ≤ T) : ∃ x, ‖x‖ ≤ R ∧ B ≤ p.curve T x := by
  rw [curve,p.after p.horizon]
  exact p.crossing h

end Mesh

end Walk

end Landau

end FengWangKac
