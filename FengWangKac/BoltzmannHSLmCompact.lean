import FengWangKac.BoltzmannHSLmSpace

/-! # One subsequence converges in L¹ at every time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Relaxation

namespace Scheme

variable (S : Scheme b γ f)

def observed (i : ℚ × ℕ) (n : ℕ) : Space :=
  embed (blur (fraction i.2) (S.path n (max (i.1 : ℝ) 0)))

theorem sampling (ht : 0 ≤ t) (hε : 0 < ε) :
    ∃ i, ∀ n, dist (embed (S.path n t)) (S.observed i n) < ε := by
  have hp := S.modulus_pos
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show t < t + ε/2/S.modulus from
    lt_add_of_pos_right _ (by positivity))
  have hqt := ht.trans hq.le
  have hz : S.modulus * |t-(q:ℝ)| < ε/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr hq.le)]
    exact (lt_div_iff₀' hp).mp (by linarith only [hq'])
  have he := ((fraction_limit.sqrt.const_mul 2).const_mul (1+Fisher.information f))
  rw [Real.sqrt_zero,mul_zero,mul_zero] at he
  obtain ⟨k,hk⟩ := (he.eventually (gt_mem_nhds (half_pos hε))).exists
  refine ⟨(q,k),fun n => ?_⟩
  unfold observed
  dsimp only
  rw [max_eq_left hqt]
  have hi := (S.positive n ht).integrable
  have hj := (S.positive n hqt).integrable
  have hh := (blur_density (S.positive n hqt) (fraction_range k).1).integrable
  refine (dist_triangle _ (embed (S.path n q)) _).trans_lt ?_
  rw [dist_embed hi hj,dist_embed hj hh,velocityL1_comm (S.path n q)]
  exact (add_lt_add ((S.lipschitz n ht hqt).trans_lt hz)
    ((S.approximate n hqt (fraction_range k).1).trans_lt hk)).trans_eq (add_halves _)

theorem compact :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ t ≥ 0, ∃ y : Space,
      Tendsto (fun n => embed (S.path (φ n) t)) atTop (𝓝 y) := by
  obtain ⟨φ,hφ,h⟩ := diagonal S.observed (fun i ψ =>
    S.compact_blur (le_max_right _ _) (fraction_range i.2).1 ψ)
  refine ⟨φ,hφ,fun t ht => cauchySeq_tendsto_of_complete ?_⟩
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  obtain ⟨i,hi⟩ := S.sampling ht (show 0 < ε/3 by positivity)
  obtain ⟨y,hy⟩ := h i
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (ε/3) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  refine (dist_triangle4 _ (S.observed i (φ m)) (S.observed i (φ n)) _).trans_lt ?_
  have he := hN m hm n hn
  rw [dist_comm (S.observed i (φ n))]
  linarith only [hi (φ m),he,hi (φ n)]

end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
