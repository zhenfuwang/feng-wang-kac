import FengWangKac.BoltzmannCoerciveEstimate

/-! # Subsequence extraction under uniform bounds on each velocity ball -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace HardRelaxation
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x y z x' y' z' U B' N P Q Y₀ η δ₀ μ₀ ξ ρ θ₀ h₀ k₀ : ℝ}
variable {u₀ u₁ v₀ v₁ w₀ w₁ z₀ z₁ : ℝ} {e : Event} {h : Velocity → ℝ}
variable {zv : Velocity} {seq : ℕ → Velocity → ℝ}
open Metric
variable {U₀ : Orthogonal} {T₀ T₁ T₂ : Velocity → Velocity} {w' v' z'v : Velocity}
variable {κ : Velocity → ℝ} {φ : ℕ → ℕ} {μ' : Measure Pair}

open TopologicalSpace

def OnBalls (seq : ℕ → Velocity → ℝ) :=
  ∀ R : ℝ, 1 ≤ R → ∃ K > (0:ℝ), ∀ n, OnBall R K (seq n)

theorem OnBalls.pointwise (hs : OnBalls seq) (x : Velocity) :
    ∃ M : ℝ, ∀ n, seq n x ∈ Icc (-M) M := by
  obtain ⟨K,_,hk⟩ := hs (1+‖x‖) (le_add_of_nonneg_right (norm_nonneg _))
  exact ⟨K,fun n => abs_le.mp ((hk n).bound x (le_add_of_nonneg_left zero_le_one))⟩

theorem OnBalls.cauchy (hs : OnBalls seq)
    (hw : ∀ i, CauchySeq (fun n => seq (φ n) (denseSeq Velocity i))) (x : Velocity) :
    CauchySeq (fun n => seq (φ n) x) := by
  obtain ⟨K,hK,hk⟩ := hs (‖x‖+1) (le_add_of_nonneg_left (norm_nonneg _))
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨i,hi⟩ := (denseRange_denseSeq Velocity).exists_dist_lt x
    (show 0 < min 1 (ε/4/K) by positivity)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hi
  let y := denseSeq Velocity i
  have hy : ‖y‖ ≤ ‖x‖+1 := by
    rw [dist_eq_norm] at h₁
    linarith only [show ‖x-y‖ < 1 from h₁,(abs_le.mp (abs_norm_sub_norm_le x y)).1]
  have hb (n : ℕ) : dist (seq (φ n) x) (seq (φ n) y) ≤ ε/4 := by
    rw [Real.dist_eq]
    exact ((hk _).lip x y (le_add_of_nonneg_right zero_le_one) hy).trans
      (by rw [mul_comm]; exact ((lt_div_iff₀ hK).mp h₂).le)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (hw i) (ε/4) (by positivity)
  refine ⟨N,fun m hm n hn => ?_⟩
  refine (dist_triangle4 _ (seq (φ m) y) (seq (φ n) y) _).trans_lt ?_
  rw [dist_comm (seq (φ n) y)]
  have he : dist (seq (φ m) y) (seq (φ n) y) < ε/4 := hN m hm n hn
  linarith only [he,hb m,hb n,hε]

end HardRelaxation

end FengWangKac.Boltzmann
