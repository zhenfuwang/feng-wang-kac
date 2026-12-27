import FengWangKac.BoltzmannDecayFlux

/-! # A bilinear bound with half the incoming polynomial order -/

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

theorem Second.paired_bound (hf : Second (2*k) f L) (hg : Second (2*k) g M)
    (hb : b.Folded) (hγ : VerySoft γ) (hw : ∀ z, W z ≤ full b γ z) (p : Pair) :
    ‖paired W f g p‖ ≤ (L*M * tail k p.1 * (10*b.betaTwo)) * radial k γ p.1 p.2 := by
  have hn : 0 ≤ L*M * tail k p.1 * b.betaTwo :=
    mul_nonneg (mul_nonneg (mul_nonneg hf.nonneg hg.nonneg)
      (tail_pos _ _).le) b.second_pos.le
  have hh := norm_integral_le_of_norm_le ((b.second_integrable (incoming p)).const_mul _)
    (ae_of_all _ (hf.angular hg hb hw p))
  rw [integral_const_mul,b.second_integral] at hh
  rw [paired,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1:ℝ)/2 ≤ 1)).trans ?_
  refine hh.trans ?_
  linarith only [mul_le_mul_of_nonneg_left (cost_radial hγ k p) hn]

theorem Second.paired_int (hf : Second (2*k) f L) (hg : Second (2*k) g M)
    (hb : b.Folded) (hγ : VerySoft γ) (hw : ∀ z, W z ≤ full b γ z)
    (hk : 4 ≤ k) (v : Velocity) : Integrable (fun w => paired W f g (v,w)) :=
  ((radial_int hk hγ v).integrable.const_mul (L*M*tail k v*(10*b.betaTwo))).mono'
    ((paired_meas W hf.continuous.measurable hg.continuous.measurable).comp
      measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun w => hf.paired_bound hg hb hγ hw (v,w))

theorem Second.collision_bound (hf : Second (2*k) f L) (hg : Second (2*k) g M)
    (hb : b.Folded) (hγ : VerySoft γ) (hw : ∀ z, W z ≤ full b γ z)
    (hk : 4 ≤ k) (v : Velocity) :
    |collision W f g v| ≤ L*M*price k b γ * tail k v := by
  have hn := mul_nonneg (mul_nonneg (mul_nonneg hf.nonneg hg.nonneg) (tail_pos k v).le)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) b.second_pos.le)
  have hh := (radial_int hk hγ v).scale hn
  rw [collision,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hh.integrable
    (ae_of_all _ fun w => hf.paired_bound hg hb hγ hw (v,w))).trans (hh.le.trans_eq ?_)
  unfold price
  ring

theorem Second.collision_int (hf : Second (2*k) f L) (hg : Second (2*k) g M)
    (hb : b.Folded) (hγ : VerySoft γ) (hw : ∀ z, W z ≤ full b γ z)
    (hk : 4 ≤ k) : Integrable (collision W f g) :=
  ((tail_int hk).const_mul _).mono'
    (collision_meas W hf.continuous.measurable hg.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (hf.collision_bound hg hb hγ hw hk v))

end Decay

end FengWangKac.Boltzmann
