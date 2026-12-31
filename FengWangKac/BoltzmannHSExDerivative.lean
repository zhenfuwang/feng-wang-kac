import FengWangKac.BoltzmannHSExCut

/-! # Time dependence of the truncated Gaussian moment -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Exponential
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}

variable {φ : ℝ → ℝ}

theorem term_continuous (N : ℕ) : Continuous (term N) := by
  unfold term
  fun_prop

theorem mean_continuous (hu : LogSolution b γ u τ c C a A L)
    (hφ : ContinuousOn φ (Icc 0 τ)) (N : ℕ) :
    ContinuousOn (fun t => mean N (φ t) (u t)) (Icc 0 τ) := by
  induction N with
  | zero =>
    exact (continuousOn_const (c := 1)).congr fun _ ht => mean_zero (hu.slice _ ht).density _
  | succ N ih =>
    refine (ih.add (((term_continuous (N+1)).comp_continuousOn hφ).mul
      (moment_continuous (Nat.succ_pos N) hu))).congr ?_
    exact fun _ ht => mean_succ (hu.slice _ ht) _ _

theorem mean_derivative (hu : LogSolution b γ u τ c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (ht : t ∈ Ioo 0 τ)
    (hφ : HasDerivAt φ d t) (N : ℕ) :
    HasDerivAt (fun s => mean (N+1) (φ s) (u s))
      (d * reserve N (φ t) (u t) +
        ∑ k ∈ Finset.range N, term (k+2) (φ t) * rate b γ (k+2) (u t)) t := by
  have ht' := Ioo_subset_Icc_self ht
  have hf := hu.slice _ ht'
  induction N with
  | zero =>
    rw [reserve_zero,Finset.range_zero,Finset.sum_empty,add_zero]
    have h := (hφ.mul_const (moment 2 (u t))).const_add 1
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have hm := energy_conserved (hu.slice _ hs) hu.initial (LongTime.moments hu hb hγ hs)
    have hm' := energy_conserved hf hu.initial (LongTime.moments hu hb hγ ht')
    rw [mean_succ (hu.slice _ hs),mean_zero (hu.slice _ hs).density]
    norm_num [hm,hm',term]
  | succ N ih =>
    have hm := moment_derivative (by omega : 0 < N+2) hu hb hγ ht
    have hc : HasDerivAt (fun s => term (N+2) (φ s))
        (term (N+1) (φ t) * d) t := (term_derivative (N+1) (φ t)).comp t hφ
    have he := ih.add (hc.mul hm)
    rw [reserve_succ hf,Finset.sum_range_succ]
    convert he.congr_of_eventuallyEq (f₁ := fun s => mean (N+1+1) (φ s) (u s))
      (by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
        exact mean_succ (hu.slice _ hs) _ _) using 1
    ring

end FengWangKac.Boltzmann.Continuation.Exponential
