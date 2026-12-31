import FengWangKac.BoltzmannBackwardTrace
import FengWangKac.BoltzmannTerminalAlternative
import FengWangKac.BoltzmannHSUpCriterion

/-! # Single-time criteria for global classical solutions and chaos estimates -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

theorem growth_lower (hf : Density f) (h : Growth f 3) (hm : 0 < m) (hm' : m ≤ 3) :
    Growth f m := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨max K 1,lt_max_of_lt_right one_pos,fun ξ r hr => ?_⟩
  rcases le_total r 1 with hu|hu
  · exact (h ξ r hr).trans (mul_le_mul (le_max_left _ _)
      (rpow_le_rpow_of_exponent_ge hr hu hm') (by positivity) (by positivity))
  have hh : average f ξ r ≤ 1 := by
    rw [← hf.mass]
    exact integral_mono (average_int hr hf.integrable ξ) hf.integrable
      (fun w => mul_le_of_le_one_left (hf.nonneg w) (probe_le hr _ _))
  exact hh.trans (one_le_mul_of_one_le_of_one_le (le_max_right _ _) (one_le_rpow hu hm.le))

/-- The constant in the velocity estimate can depend arbitrarily on the
individual time. No local uniformity in time is required. -/
theorem growth_iff (hf : Datum f C a L) (hP : P.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hΛ : γ^2 ≤ 4*Λ)
    (H : Partial.Balance γ ν₀ σ₀ k₀) (h : (2+σ₀)*(ν₀+σ₀) < m*(ν₀-σ₀))
    (hm : 0 < m) (hm' : m ≤ 3) :
    (∀ t > 0, Growth (u t) m) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded P.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  constructor
  · intro ht
    rcases Terminal.lifespan hf hb P.soft with he|⟨T,hT⟩
    · apply (Partial.global_iff hf H hb hg hΛ hP).mp
      refine Set.eq_empty_iff_forall_notMem.mpr (fun t hs => ?_)
      exact disjoint_left.mp ((he t hs.1).avoids hf hb hP) ⟨hs.1.le,le_rfl⟩ hs
    exact (concentration hf hP hb hg hΛ H h hT (ht T hT.1)).elim
  rintro ⟨q,_,hq,hu⟩ t ht
  obtain ⟨c,K,r,B,hq'⟩ := hq.solution t ht.le
  have hz := hP.density t ht.le
  refine growth_lower hz (growth_of_bounded hz (le_max_right K 0) ?_) hm hm'
  filter_upwards [hu t ht.le] with v hv
  exact hv.trans_le (((hq'.slice _ (right_mem_Icc.mpr ht.le)).bounds.upper_const _).trans
    (le_max_left K 0))

theorem slice_iff (hf : Datum f C a L) (hP : P.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hΛ : γ^2 ≤ 4*Λ)
    (H : Partial.Balance γ ν₀ σ₀ k₀) (h : (2+σ₀)*(ν₀+σ₀) < 3*(ν₀-σ₀)) :
    (∀ t > 0, ∃ M, ∀ᵐ v, u t v ≤ M) ↔
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded P.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  constructor
  · intro hh
    apply (growth_iff hf hP hb hg hΛ H h (by norm_num) le_rfl).mp
    intro t ht
    obtain ⟨M,hM⟩ := hh t ht
    exact growth_of_bounded (hP.density t ht.le) (le_max_right M 0)
      (hM.mono fun _ hv => hv.trans (le_max_left _ _))
  rintro ⟨q,_,hq,hu⟩ t ht
  obtain ⟨c,K,r,B,hq'⟩ := hq.solution t ht.le
  exact ⟨K,(hu t ht.le).mono fun v hv =>
    hv.trans_le ((hq'.slice _ (right_mem_Icc.mpr ht.le)).bounds.upper_const v)⟩

end Continuation.Backward
end FengWangKac.Boltzmann
