import FengWangKac.BoltzmannDecayMirror

/-! # An angular majorant for the reflected collision product -/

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

def cost (p : Pair) := 2*speed p + 8*speed p^2

theorem cost_nonneg (p : Pair) : 0 ≤ cost p := by
  have hp := speed_nonneg p
  unfold cost
  positivity

theorem Second.pair (hf : Second (2*k) f L) (hg : Second (2*k) g M)
    (p : Pair) (σ : Direction) :
    |mirrorSum (product f g) p σ| ≤
      L*M * (tail k p.1 * tail k p.2) * cost p * (1-dot (incoming p) σ) := by
  have hp := mul_nonneg (mul_nonneg hf.nonneg hg.nonneg)
    (mul_nonneg (tail_pos k p.1).le (tail_pos k p.2).le)
  have ht := sub_nonneg.mpr (dot_le (incoming p) σ)
  rw [mul_assoc _ (cost p)]
  rcases le_total ‖shift p σ‖ (1/2:ℝ) with hx|hx
  · let y := shift p (Boltzmann.mirror (incoming p) σ)
    have he : ‖y‖ = ‖shift p σ‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
        unfold y
        rw [shift_square,dot_mirror,shift_square])
    have hy : ‖y‖ ≤ 1 := by linarith only [hx,he]
    have hs : ‖shift p σ+y‖ ≤ 1 := (norm_add_le _ _).trans (by linarith only [hx,he])
    rw [mirrorSum_product]
    refine (hf.pair_small hg (by linarith only [hx]) hy hs he p).trans ?_
    have hr := tail_trade k (p := p) (q := p) rfl
    have hL := mul_nonneg hf.nonneg hg.nonneg
    refine mul_le_mul (mul_le_mul_of_nonneg_left hr hL) ?_ (by positivity) hp
    unfold y cost
    rw [shift_sum_norm,shift_square]
    linarith only [mul_nonneg (sq_nonneg (speed p)) ht]
  refine (hf.pair_large hg p σ).trans (mul_le_mul_of_nonneg_left ?_ hp)
  have h₁ : 4 ≤ 16*‖shift p σ‖^2 := by nlinarith only [hx]
  rw [shift_square] at h₁
  unfold cost
  linarith only [h₁,mul_nonneg (speed_nonneg p) ht]

theorem Second.angular (hf : Second (2*k) f L) (hg : Second (2*k) g M)
    (hb : b.Folded) (hw : ∀ z, W z ≤ full b γ z) (p : Pair) (σ : Direction) :
    ‖W (p,σ)*mirrorSum (product f g) p σ‖ ≤
      L*M * (tail k p.1 * tail k p.2) * cost p * speed p^γ *
        secondWeight b (dot (incoming p) σ) :=
  angular_density_bound hb hw (mul_nonneg (mul_nonneg (mul_nonneg hf.nonneg hg.nonneg)
    (mul_nonneg (tail_pos _ _).le (tail_pos _ _).le)) (cost_nonneg _)) (hf.pair hg p σ)

end Decay

end FengWangKac.Boltzmann
