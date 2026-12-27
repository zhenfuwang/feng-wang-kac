import FengWangKac.BoltzmannJetLimit

/-! # Second-order spatial bounds for pointwise limits of cubic profiles -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open Sums Higher HigherBernstein Bernstein
open scoped ContDiff

variable {P A B : Velocity → ℝ} {I J K : Word} {i j : Fin 3}
variable {n k : ℕ} {x : Spin} {L₀ K₀ Λ : ℝ}
variable {ρ : Measure ℝ} {δ : ℝ}

theorem Cubic.limit_test {u : ℕ → Velocity → ℝ} (hc : ∀ n, Cubic (u n) m L)
    (hu : ∀ v, Tendsto (fun n => u n v) atTop (𝓝 (h v))) : TestBound h (9*L) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hl : (↑U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hp := (hc 0).pos
  obtain ⟨hd,hd'⟩ := Cubic.limit_derivative (h := h) (U := U) (I := []) hc (by simp)
    (fun v => (hu v).mono_left hl)
  have hf (i : Fin 3) := Cubic.limit_derivative (h := D (basis i) h) (I := [i])
    hc (by simp) (hd' i)
  have he (i j : Fin 3) : Continuous (D (basis i) (D (basis j) h)) := by
    apply LipschitzWith.continuous (K := ⟨9*L,by positivity⟩)
    apply LipschitzWith.of_dist_le_mul
    intro v w
    rw [Real.dist_eq,dist_eq_norm]
    exact le_of_tendsto ((((hf j).2 i v).sub ((hf j).2 i w)).abs)
      (Eventually.of_forall fun n =>
        ((hc n).first_bound (I := [i,j]) (by simp)).increment v w)
  have hs : ContDiff ℝ 2 h := by
    have hs' (j : Fin 3) : ContDiff ℝ (1 : ℕ) (D (basis j) h) :=
      smooth_of_directions (n := 0) (hf j).1 (fun i => by simpa using he i j)
    simpa using smooth_of_directions (n := 1) hd hs'
  refine ⟨by positivity,hs,fun v => ?_,fun v => ?_,fun v => ?_⟩
  · exact le_of_tendsto (hu v).norm
      (Eventually.of_forall fun n => ((hc n).test (I := []) (by simp)).value v)
  · refine (first_basis_bound (C := L) ?_).trans (by linarith)
    exact fun i => le_of_tendsto (hd' i v).abs
      (Eventually.of_forall fun n => (hc n).bound [i] (by simp) v)
  · refine (second_basis_bound hs (C := L) ?_).trans_eq (by ring)
    exact fun i j => le_of_tendsto ((hf j).2 i v).abs
      (Eventually.of_forall fun n => (hc n).bound [i,j] (by simp) v)

theorem LocalData.ApproxLimit.test {D : LocalData b γ a f} (U : D.ApproxLimit)
    (ht : t ∈ Icc 0 D.T) : TestBound (U.H t) (9*D.L) :=
  Cubic.limit_test (fun n => D.path_cubic (U.range n) ht) (U.pointwise t ht)

end FengWangKac.Boltzmann
