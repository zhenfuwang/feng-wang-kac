import FengWangKac.LandauCutLimit

/-! # An early stop in the limit attains the threshold at a finite velocity -/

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

namespace Extraction
open Family
variable (Z : Extraction a B T f)

theorem hit_radius (n : ℕ) (hx : Z.family.flow n (Z.family.stop n) x = B) :
    ‖x‖ ≤ Z.K/B := by
  have ht := right_mem_Icc.mpr (Z.family.solves n).time.1.le
  have h : |Z.family.flow n (Z.family.stop n) x| ≤ Z.K*weight 4 x :=
    Z.uniform.decay n _ ht [] (by simp) x
  have hb := Z.family.size_pos
  have hw := bracket_pos x
  rw [hx,abs_of_pos hb,weight,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at h
  rw [le_div_iff₀' hb]
  exact (mul_le_mul_of_nonneg_left ((norm_le_bracket x).trans
    (le_self_pow₀ (bracket_ge_one x) (by decide : 2*4 ≠ (0:ℕ)))) hb.le).trans h

theorem hit (ht : Z.τ < T) : ∃ x, ‖x‖ ≤ Z.K/B ∧ Z.u Z.τ x = B := by
  classical
  have he : ∀ᶠ n in atTop, Z.family.stop n < T := Z.stop_limit.eventually (gt_mem_nhds ht)
  choose! y hy using fun n => (Z.family.solves n).hit
  have hb : ∀ᶠ n in atTop, y n ∈ closedBall (0:Velocity) (Z.K/B) :=
    he.mono fun n hn => by simpa using Z.hit_radius n (hy n hn).2
  obtain ⟨x,hx,φ,hφ,hc⟩ := (isCompact_closedBall _ _).tendsto_subseq' hb.frequently
  have hd := Z.moving (s := Z.family.stop ∘ φ) hφ.tendsto_atTop
    (Z.stop_limit.comp hφ.tendsto_atTop) hc
  refine ⟨x,by simpa using hx,tendsto_nhds_unique_of_eventuallyEq hd tendsto_const_nhds ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually he] with n hn
  dsimp only [Function.comp_apply]
  rw [Z.family.frozen_eq (right_mem_Icc.mpr (Z.family.solves (φ n)).time.1.le)]
  exact (hy _ hn).2

theorem positive : 0 < Z.τ := by
  rcases Z.horizon.1.eq_or_lt with h|h
  · obtain ⟨x,_,hx⟩ := Z.hit (h ▸ Z.family.time)
    rw [← h,Z.initial] at hx
    have hh : f x ≤ a.L₀ := (le_abs_self _).trans (Z.family.density.bounded _)
    exact ((hh.trans_lt Z.family.level).ne hx).elim
  exact h

end Extraction

end Cut

end Landau

end FengWangKac
