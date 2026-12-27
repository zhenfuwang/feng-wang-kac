import FengWangKac.BoltzmannDecayTranslationGap

/-! # The local classical equation with four weighted spatial derivatives -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


namespace Decay
open Sums
open scoped ContDiff
variable {b : Angular} {β : ℝ → ℝ} {γ C D A B K L M R r t s a c T θ l ν : ℝ}
variable {i j k m n : ℕ} {f g h u₀ : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {v w x y z δ η ξ ζ : Velocity} {p q : Pair} {σ : Direction} {W : Rate}
variable {F G H : Pair → ℝ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A classical solution in the weighted regularity class used in Section 14.
The strong collision integral uses the reflected gain minus loss, including
at any zeros of the density. -/
structure ClassicalFlow (b : Angular) (γ : ℝ) (u : ℝ → Velocity → ℝ) (T L : ℝ) : Prop where
  time : 0 < T
  nonneg : ∀ t ∈ Icc (0:ℝ) T, ∀ v, 0 ≤ u t v
  smooth : ∀ t ∈ Icc (0:ℝ) T, Jet 24 4 (u t) L
  equation : ∀ t ∈ Icc (0:ℝ) T, ∀ v, HasDerivWithinAt (fun s => u s v)
    (collision (full b γ) (u t) (u t) v) (Icc 0 T) t

theorem ClassicalFlow.initial (h : ClassicalFlow b γ u T L) : Jet 24 4 (u 0) L :=
  h.smooth 0 (left_mem_Icc.mpr h.time.le)

theorem ClassicalFlow.first (h : ClassicalFlow b γ u T L) (ht : t ∈ Icc (0:ℝ) T)
    (x v : Velocity) : HasDerivWithinAt (fun s => inc x (u s) v)
      (inc x (collision (full b γ) (u t) (u t)) v) (Icc 0 T) t :=
  (h.equation t ht (v+x)).sub (h.equation t ht v)

theorem ClassicalFlow.mixed (h : ClassicalFlow b γ u T L) (ht : t ∈ Icc (0:ℝ) T)
    (x y v : Velocity) : HasDerivWithinAt (fun s => inc y (inc x (u s)) v)
      (inc y (inc x (collision (full b γ) (u t) (u t))) v) (Icc 0 T) t :=
  (h.first ht x (v+y)).sub (h.first ht x v)

theorem time_bound {F G : ℝ → ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T)
    (hd : ∀ r ∈ Icc (0:ℝ) T, HasDerivWithinAt F (G r) (Icc 0 T) r)
    (hb : ∀ r ∈ Icc (0:ℝ) T, |G r| ≤ D) : |F t - F s| ≤ D * |t-s| := by
  simp only [← Real.norm_eq_abs] at hb ⊢
  exact (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb hs ht

theorem Second.lower (hf : Second k f L) (he : j ≤ k) : Second j f L := by
  have hh (v) := mul_le_mul_of_nonneg_left (tail_anti he v) hf.nonneg
  exact ⟨hf.continuous,fun v => (hf.value v).trans (hh v),
    fun hx v => (hf.first hx v).trans (mul_le_mul_of_nonneg_right (hh v) (norm_nonneg _)),
    fun hx hy v => (hf.second hx hy v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hh v) (norm_nonneg _)) (norm_nonneg _))⟩

end Decay

end FengWangKac.Boltzmann
