import FengWangKac.BoltzmannHighRare

/-! # Absolute and one-sided bounds for the reference projection on a band -/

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

theorem BandBounds.row (h : BandBounds W f m δ s B) (v : Velocity) :
    Expected (h.density.law : Measure Velocity) (fun w => |excess W f (v,w)|)
      (B / bandTail δ m * (highMark m v + B*bandTail δ m^16)) := by
  have ht := bandTail_pos δ m
  have hm := measurable_excess h.density h.measurable W
  exact (((Expected.const _ (highMark m v)).add h.tail).scale (div_nonneg h.pos.le ht.le)).mono
    (by fun_prop) (fun _ => abs_nonneg _) (fun w => h.kernel (v,w))

theorem BandBounds.proj_abs (h : BandBounds W f m δ s B) (v : Velocity) :
    |projection W f v| ≤ B / bandTail δ m * (highMark m v + B*bandTail δ m^16) := by
  rw [projection,← h.density.integral_law (fun w => excess W f (v,w)),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (h.row v).integrable ?_).trans (h.row v).le
  exact ae_of_all _ fun w => (Real.norm_eq_abs _).le

theorem BandBounds.proj_loss (h : BandBounds W f m δ s B) (v : Velocity) :
    -projection W f v ≤ (B+B^2)*bandGrowth s m * (highMark m v + B*bandTail δ m^16) := by
  have ht := bandTail_pos δ m
  have hu := bandTail_le h.decay h.level
  have hv := highMark_nonneg m v
  have hb := h.pos
  have hg := h.growth
  have hg' := zero_le_one.trans hg
  have hi := (((Expected.const _ (highMark m v)).add h.tail).scale
    (mul_nonneg hb.le hg')).add ((h.tail.scale hv).scale (div_nonneg hb.le ht.le))
  have hx : Integrable (fun w => excess W f (v,w)) (h.density.law : Measure Velocity) :=
    (h.row v).integrable.mono' (((measurable_excess h.density h.measurable W).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (ae_of_all _ fun w => (Real.norm_eq_abs _).le)
  rw [projection,← h.density.integral_law (fun w => excess W f (v,w)),← integral_neg]
  refine ((integral_mono hx.neg hi.integrable (fun w => h.loss (v,w))).trans hi.le).trans ?_
  have he : B / bandTail δ m * (highMark m v * (B * bandTail δ m^16)) ≤
      B^2 * bandGrowth s m * (highMark m v + B*bandTail δ m^16) := by
    rw [show B / bandTail δ m * (highMark m v * (B * bandTail δ m^16)) =
      B^2 * bandTail δ m^15 * highMark m v by field_simp]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((pow_le_one₀ ht.le hu).trans hg)
      (sq_nonneg B)) (le_add_of_nonneg_right (by positivity)) hv (by positivity)
  linarith only [he]

theorem BandBounds.centered_abs (h : BandBounds W f m δ s B) (p : Pair) :
    |centered W f p| ≤ 2*B / bandTail δ m * (eitherMark m p + B * bandTail δ m^16) := by
  rw [centered]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (h.kernel p)
    (h.proj_abs p.1))) (h.proj_abs p.2)).trans_eq ?_)
  unfold eitherMark
  ring

end FengWangKac.Boltzmann
