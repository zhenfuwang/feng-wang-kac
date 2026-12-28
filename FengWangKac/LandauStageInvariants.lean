import FengWangKac.LandauStageMoments

/-! # Conservation of the momentum vector and kinetic energy -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

namespace Run
variable (W : Run Z S)

theorem moment_eq_initial (hψ : LandauMoment ψ M) (ht : t ∈ Icc 0 S) :
    (∫ v, ψ v * W.u t v) = ∫ v, ψ v * W.u 0 v := by
  rcases ht.1.eq_or_lt with rfl|h
  · rfl
  let m := fun s => ∫ v, ψ v * W.u s v
  have hc : ContinuousOn m (Icc 0 t) :=
    (W.moment_continuous hψ).mono (Icc_subset_Icc le_rfl ht.2)
  have hd (r) (hr : r ∈ Ioo 0 t) := W.moment_derivative hψ ⟨hr.1,hr.2.trans_le ht.2⟩
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope m h hc (fun r hr =>
    (hd r hr).differentiableAt.differentiableWithinAt)
  have hz : deriv m s = 0 := (hd s hs).deriv
  rw [hz,sub_zero,eq_div_iff h.ne',zero_mul] at he
  exact sub_eq_zero.mp he.symm

theorem momentum_int (t : ℝ) (ht : 0 ≤ t) :
    Integrable (fun v => W.u t v • v) := by
  obtain ⟨l,hl,L,_,hp⟩ := W.profile
  refine (integrable_entropyEnvelope hl 1 L).mono'
    ((W.flow.slice t ht).smul continuous_id).aestronglyMeasurable ?_
  filter_upwards [(hp t ht).upper] with v hv
  rw [norm_smul,Real.norm_of_nonneg (W.flow.pos t ht v).le,mul_comm]
  have hnorm := (norm_le_bracket v).trans (le_self_pow₀ (bracket_ge_one v) (by decide : 2 ≠ (0 : ℕ)))
  rw [entropyEnvelope,one_mul]
  exact mul_le_mul hnorm hv (W.flow.pos t ht v).le (sq_nonneg _)

theorem momentum (ht : t ∈ Icc 0 S) : (∫ v, W.u t v • v) = 0 := by
  have he (p : Velocity) (s : ℝ) (hs : 0 ≤ s) :
      ⟪p,∫ v, W.u s v • v⟫_ℝ = ∫ v, ⟪p,v⟫_ℝ * W.u s v := by
    have hi : ⟪p,∫ v, W.u s v • v⟫_ℝ = ∫ v, ⟪p,W.u s v • v⟫_ℝ :=
      ((innerSL ℝ p).integral_comp_comm (W.momentum_int s hs)).symm
    rw [hi]
    exact integral_congr_ae (ae_of_all _ fun v => by simp only [real_inner_smul_right,mul_comm])
  apply ext_inner_left ℝ
  intro p
  rw [he p t ht.1,W.moment_eq_initial (LandauMoment.linear p) ht,
    ← he p 0 le_rfl,W.density.momentum]

theorem energy (ht : t ∈ Icc 0 S) : (∫ v, ‖v‖ ^ 2 * W.u t v) = 3 :=
  (W.moment_eq_initial LandauMoment.kinetic ht).trans W.density.energy

end Run

end Stage

end Landau

end FengWangKac
