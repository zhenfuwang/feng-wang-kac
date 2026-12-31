import FengWangKac.BoltzmannRestartDual

/-! # Selecting cutoffs for simultaneous duality and exponential accuracy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}

/-- The angular cutoff may depend on the particle count and the terminal
observable. The physical law in both pairings is the exact non-cutoff law. -/
theorem select (h : P.Limit φ u) (hf : LogSlice f c C a A L)
    (B₀ : ∀ n, Fluctuation.Terminal n) (hs : 0 ≤ s) (ht : s ≤ T) (size : ℕ → ℕ) :
    ∃ j : ℕ → ℕ, Fast size (fun n => totalGap b γ u s T n (j n)) ∧
      Tendsto (fun n => ⟪particles hf P.base.folded P.soft n s,read P (B₀ n) T s (j n)⟫_ℝ -
        ⟪particles hf P.base.folded P.soft n T,(B₀ n).test⟫_ℝ) atTop (𝓝 0) := by
  let G := fun n j => (2:ℝ)^(n*size n) * totalGap b γ u s T n j
  let E := fun n j => ⟪particles hf P.base.folded P.soft n s,read P (B₀ n) T s j⟫_ℝ -
      ⟪particles hf P.base.folded P.soft n T,(B₀ n).test⟫_ℝ
  have hh (n : ℕ) : ∃ j, 2 ≤ n → ‖G n j‖ ≤ fraction n ∧ ‖E n j‖ ≤ fraction n := by
    by_cases hn : 2 ≤ n
    · have hg : Tendsto (G n) atTop (𝓝 0) := by
        simpa only [zero_div,mul_zero] using ((((shift_limit h hs T).div_const 2).const_mul
          (n:ℝ)).const_mul ((2:ℝ)^(n*size n)))
      have he : Tendsto (E n) atTop (𝓝 0) := by
        simpa only [sub_self] using ((read_limit P hf hn (B₀ n) hs ht).sub_const
          ⟪particles hf P.base.folded P.soft n T,(B₀ n).test⟫_ℝ)
      have hp := (fraction_range n).1
      obtain ⟨j,hj,hj'⟩ := ((hg.norm.eventually (gt_mem_nhds (by simpa using hp :
          ‖(0:ℝ)‖ < fraction n))).and
        (he.norm.eventually (gt_mem_nhds (by simpa using hp : ‖(0:ℝ)‖ < fraction n)))).exists
      exact ⟨j,fun _ => ⟨hj.le,hj'.le⟩⟩
    exact ⟨0,fun h => (hn h).elim⟩
  choose j hj using hh
  refine ⟨j,?_,squeeze_zero_norm' ((eventually_ge_atTop 2).mono fun n hn => (hj n hn).2)
    fraction_limit⟩
  intro k _
  refine squeeze_zero_norm' ?_ fraction_limit
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop k] with n hn hk
  refine le_trans ?_ (hj n hn).1
  unfold G
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2^(k*size n)),
    Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2^(n*size n))]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hk)) (norm_nonneg _)

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
