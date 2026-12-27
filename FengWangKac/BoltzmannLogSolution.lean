import FengWangKac.BoltzmannSectorError
import FengWangKac.BoltzmannSoftReference

/-! # Time-integrated reference solutions with logarithmic derivative bounds -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}

structure LogSolution (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (T c C a A L : ℝ) : Prop where
  time : 0 ≤ T
  slice : ∀ t ∈ Icc 0 T, LogSlice (u t) c C a A L
  integrable : ∀ v, IntervalIntegrable (fun t => softQ b γ (u t) v) volume 0 T
  equation : ∀ v, ∀ t ∈ Icc 0 T, u t v = u 0 v + ∫ r in (0:ℝ)..t, softQ b γ (u r) v

theorem LogSlice.datum (h : LogSlice f c C a A L) : GaussianDatum f C a :=
  ⟨h.bounds.upper_pos,h.bounds.decay,h.density.integrable,h.density.mass,
    ae_of_all _ fun v => ⟨(h.density.pos v).le,h.bounds.upper v⟩⟩

namespace LogSolution

theorem initial (h : LogSolution b γ u T c C a A L) : LogSlice (u 0) c C a A L :=
  h.slice 0 (left_mem_Icc.mpr h.time)

theorem continuous_time (h : LogSolution b γ u T c C a A L) (v : Velocity) :
    ContinuousOn (fun t => u t v) (Icc 0 T) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' (h.integrable v) left_mem_uIcc
  rw [uIcc_of_le h.time] at hc
  exact (continuousOn_const (c := u 0 v) |>.add hc).congr (h.equation v)

theorem curve (h : LogSolution b γ u T c C a A L) :
    GaussianCurve (freeze u T) T c C a A := by
  have ht : ∀ t : ℝ, min T (max t 0) ∈ Icc 0 T :=
    fun t => ⟨le_min h.time (le_max_right _ _),min_le_left _ _⟩
  refine ⟨h.time,?_,fun t _ => (h.slice _ (ht t)).density,fun t _ => (h.slice _ (ht t)).bounds⟩
  refine measurable_uncurry_of_continuous_of_measurable (fun v => ?_)
    (fun t => (h.slice _ (ht t)).continuous.measurable)
  exact (h.continuous_time v).comp_continuous (continuous_const.min
    (continuous_id.max continuous_const)) ht

theorem frozen_equation (h : LogSolution b γ u T c C a A L) (v : Velocity)
    (ht : t ∈ Icc 0 T) :
    freeze u T t v = freeze u T 0 v + ∫ r in (0:ℝ)..t, softQ b γ (freeze u T r) v := by
  rw [freeze_eq u ht,freeze_eq u (left_mem_Icc.mpr h.time),h.equation v t ht]
  congr 1
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht.1]
  intro r hr
  dsimp only
  rw [freeze_eq u ⟨hr.1,hr.2.trans ht.2⟩]

theorem reference (h : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (R : ℝ) :
    TimeReference (freeze u T) (fun t => softQ b γ (freeze u T t)) 0 T R
      (gaussianFloor c A R) (max C (densityBound L C a b.betaTwo)) := by
  have hc := h.curve
  have h₀ := h.initial.bounds
  refine ⟨h.time,h₀.floor_pos R,?_,hc.density,hc.measurable,measurable_softQ _ _ hc.measurable,
    fun t ht v hv => ⟨(hc.bounds t ht).local_floor hv,
      ((hc.bounds t ht).upper_const v).trans (le_max_left _ _)⟩,?_,
    ae_of_all _ fun v _ t ht => h.frozen_equation v ht⟩
  · refine le_trans ?_ (le_max_left _ _)
    have he : c ≤ C := by simpa [bell] using (h₀.lower 0).trans (h₀.upper 0)
    exact le_trans (mul_le_of_le_one_right h₀.lower_pos.le
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr h₀.exponent.le) (sq_nonneg _)))) he
  intro t ht v _
  rw [freeze_eq u ht]
  exact ((h.slice t ht).collision_bound hb hγ v).trans (le_max_right _ _)

end LogSolution

end FengWangKac.Boltzmann
