import FengWangKac.BoltzmannDiscreteIntegral

/-! # Pointwise compactness with a vanishing additive error in the modulus -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal InnerProductSpace

namespace FengWangKac.Boltzmann

variable {b : Angular} {ε γ ν θ s t r c a L C T R D m M : ℝ}
variable {σ τ ω e d : Direction} {v w y z : Velocity} {p : Pair}
variable {f g h : Velocity → ℝ} {β : ℝ → ℝ}

open TopologicalSpace

theorem approximate_compactness {X : Type*} [PseudoMetricSpace X] [SeparableSpace X] [Nonempty X]
    {u : ℕ → X → ℝ} {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hL : 0 < L) (hu : ∀ n x, |u n x| ≤ M)
    (hm : ∀ n x y, |u n x - u n y| ≤ L * dist x y + d n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : X → ℝ, ∀ x,
      Tendsto (fun n => u (φ n) x) atTop (𝓝 (g x)) := by
  let v (n i : ℕ) := u n (denseSeq X i)
  have hc : IsCompact {w : ℕ → ℝ | ∀ i, w i ∈ Icc (-M) M} :=
    isCompact_pi_infinite (s := fun _ => Icc (-M) M) (fun _ => isCompact_Icc)
  have hv (n) : v n ∈ {w : ℕ → ℝ | ∀ i, w i ∈ Icc (-M) M} :=
    fun _ => abs_le.mp (hu n _)
  obtain ⟨w,_,φ,hφ,hw⟩ := hc.tendsto_subseq hv
  refine ⟨φ,hφ,?_⟩
  have he (x : X) : CauchySeq (fun n => u (φ n) x) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨i,hi⟩ := (denseRange_denseSeq X).exists_dist_lt x
      (show 0 < ε/8/L by positivity)
    have ht : Tendsto (fun n => v (φ n) i) atTop (𝓝 (w i)) := tendsto_pi_nhds.mp hw i
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (ε/4) (by positivity)
    obtain ⟨J,hJ⟩ := eventually_atTop.1 ((hd.comp hφ.tendsto_atTop).eventually
      (gt_mem_nhds (show 0 < ε/8 by positivity)))
    refine ⟨max N J,fun m hm' n hn' => ?_⟩
    have hb (k : ℕ) (hk : max N J ≤ k) : dist (u (φ k) x) (v (φ k) i) ≤ ε/4 := by
      rw [Real.dist_eq]
      have hs : d (φ k) < ε/8 := hJ k (le_trans (le_max_right _ _) hk)
      exact (hm _ _ _).trans (by linarith only [(lt_div_iff₀ hL).mp hi,hs])
    have h₁ := hN m (le_trans (le_max_left _ _) hm') n (le_trans (le_max_left _ _) hn')
    exact (dist_triangle4 _ (v (φ m) i) (v (φ n) i) _).trans_lt (by
      rw [dist_comm (v (φ n) i)]
      linarith only [h₁,hb m hm',hb n hn',hε])
  exact Classical.axiomOfChoice (fun x => cauchySeq_tendsto_of_complete (he x))

end FengWangKac.Boltzmann
