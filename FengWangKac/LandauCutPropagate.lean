import FengWangKac.LandauCutAvailable

/-! # Propagating one more derivative up to the stopping time -/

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

theorem propagate_succ (n : ℕ) (T : ℝ) (hi : 3 ≤ m₀) (ha : 0 < A) (hm : 0 < M)
    (hl : 0 < L) (hc : 0 < c) (hC : 0 < C) :
    ∃ H : ℝ, 0 < H ∧ ∀ ⦃ε R B f u τ⦄, Solution ε R B T f u τ → Geometry ε R u τ L c C →
      Decay (n+1) m₀ A f → (∀ t ∈ Icc 0 τ, Decay n m₀ M (u t)) →
      ∀ t ∈ Icc 0 τ, Decay (n+1) m₀ H (u t) := by
  obtain ⟨K,hK,hk⟩ := global_dissipation n hi hm hc hC
  obtain ⟨H,hH,hh⟩ := upper_growth (m₀+m₀) T hK hl
    (by positivity : (0:ℝ) < 3^(n+1)*A^2)
  refine ⟨M+√H,by positivity,?_⟩
  intro ε R B f u τ hu hg hf hp t ht I hI x
  rcases hI.eq_or_lt with hI|hI
  · have hj := hu.spatial.square (n+1)
    have h₀ (y) : orderedSquare (n+1) (u 0) y ≤ 3^(n+1)*A^2*weight (m₀+m₀) y := by
      rw [hu.initial]
      exact square_bound fun J hj => hf J hj.le y
    have hev : Evolves (m₀+m₀) K L 0 τ (fun r => orderedSquare (n+1) (u r)) := by
      intro r hr y _
      have h := Ioc_subset_Icc_self hr
      obtain ⟨S,hS⟩ := frame_exists hu.core (hu.data _ h) y
      have hd := hk hu.core hg.large (hu.data _ h) hS (hg.elliptic _ h y S hS)
        (hg.first r h) (hp r h)
      exact ⟨_,hu.square_time h (n+1) y,hd.growth (hg.trace r h y S hS)
        (bernsteinCutoff_range _ _)⟩
    have hs := hh le_rfl hu.time.2 hj.continuous hj.regular
      (fun r hr => square_support (hu.data _ hr).support _) h₀ hev t ht x
    exact (of_square_bound hs hI).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left hm.le) (weight_pos _ _).le)
  · exact (hp t ht I (by omega) x).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (sqrt_nonneg _)) (weight_pos _ _).le)

end Cut

end Landau

end FengWangKac
