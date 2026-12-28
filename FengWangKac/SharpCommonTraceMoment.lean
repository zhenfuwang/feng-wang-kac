import FengWangKac.SharpCommonTraceProduct
import FengWangKac.KacDiagonalFatou

/-! # Uniform product moments from Fatou's lemma at the initial trace -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

open HigherBernstein Common
namespace Common

variable {l L G H h p M T c r A B C : ℝ} {n : ℕ} {P : ℝ → Configuration n → ℝ}
variable {f g : Velocity → ℝ} {u : ℝ → Velocity → ℝ} {v : Velocity} {I : Word}

theorem trace_integral {X : Type*} [MeasureSpace X]
    {F : ℝ → X → ℝ} (hC : 0 ≤ C) (hn : ∀ t y, 0 ≤ F t y)
    (ht : ∀ y, Tendsto (fun t => F t y) (𝓝[>] 0) (𝓝 (F 0 y)))
    (hb : ∀ t, 0 < t → Integrable (F t) ∧ (∫ y, F t y) ≤ C) :
    Integrable (F 0) ∧ (∫ y, F 0 y) ≤ C := by
  let t := fun m : ℕ => 1 / ((m : ℝ) + 1)
  have hp (m) : 0 < t m := by unfold t; positivity
  have hz : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall hp⟩
  have hu : liminf (fun m => ENNReal.ofReal (∫ y, F (t m) y)) atTop ≤ ENNReal.ofReal C :=
    liminf_le_of_frequently_le (Eventually.frequently (Eventually.of_forall fun m =>
      ENNReal.ofReal_le_ofReal (hb _ (hp m)).2))
  obtain ⟨hi,hd⟩ := KacDiagonal.fatou_limit (X := fun m => F (t m)) (Y := F 0)
    (fun m => (hb _ (hp m)).1) (fun m => Eventually.of_forall (hn _))
    (Eventually.of_forall fun y => (ht y).comp hz)
    (hu.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff hC).mp (hd.trans hu)⟩

theorem JetTrace.initial_moment (hl : 0 < l) (hL : 0 < L) (G H : ℝ)
    (I : Word) (hi : 0 < I.length) (hr : 1 < r) :
    ∃ C > (0:ℝ), ∀ x : JetTrace l L G H, ∀ {n : ℕ}, 1 ≤ n → (n:ℝ)*x.h^2 ≤ 1 →
      (∫ V : Configuration n, |x.h ^ I.length *
        (joint I (x.product n 0) V / x.product n 0 V)|^r * x.product n 0 V) ≤ C := by
  obtain ⟨C,hC,hc⟩ := Trial.initial_moment hl hL G H I hi hr
  refine ⟨C,hC,?_⟩
  intro x n hn hb
  let F := fun t (V : Configuration n) =>
    |x.h ^ I.length * (joint I (x.product n t) V / x.product n t V)|^r * x.product n t V
  have hpos (t V) : 0 ≤ F t V :=
    mul_nonneg (by positivity) (tensorDensity_pos (x.pos t) V).le
  have ht (V) : Tendsto (fun t => F t V) (𝓝[>] 0) (𝓝 (F 0 V)) :=
    (((x.normalized_limit V I hi).const_mul (x.h ^ I.length)).abs.rpow_const
      (Or.inr (zero_lt_one.trans hr).le)).mul (x.product_limit V)
  refine (trace_integral hC.le hpos ht ?_).2
  intro t h
  obtain ⟨d,he,hf⟩ := x.approx t h
  let y : Trial l L G H := ⟨n,hn,d,by rw [hf]; exact x.profile t,by rwa [he]⟩
  have hy := hc y
  change Moment (tensorDensity (N := n) d.ref) (fun V => d.h ^ I.length *
    (joint I (tensorDensity d.ref) V / tensorDensity d.ref V)) r C at hy
  rw [he,hf] at hy
  exact ⟨hy.int,hy.bound⟩

end Common

end FengWangKac.Sharp
